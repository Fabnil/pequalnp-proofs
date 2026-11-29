#define main old_sizing_main
#include "certificate_size.cpp"
#undef main

namespace {
struct Candidate {
    State next;
    CutSet missed;
};

std::vector<Candidate> enumerate(Search &search, const State &state) {
    std::vector<Candidate> result;
    for (unsigned i = 0; i < state.width; ++i) {
        Word a = state.wires[i];
        for (unsigned j = i + 1; j < state.width; ++j) {
            Word b = state.wires[j];
            State rest;
            rest.fuel = state.fuel - 1;
            CutSet restCuts;
            for (unsigned n = 0; n < state.width; ++n) {
                if (n != i && n != j) {
                    rest.push(state.wires[n]);
                    restCuts = restCuts | search.cuts(state.wires[n]);
                }
            }
            for (Word value : {normal(a & b), normal(a | b), normal(a & ~b), normal(b & ~a)}) {
                if (value == 0 || state.contains(value)) continue;
                assert(value != search.goal);
                for (unsigned keep = 0; keep < 4; ++keep) {
                    if (rest.width + 1 + std::popcount(keep) > state.fuel) continue;
                    State next = rest;
                    CutSet covered = restCuts | search.cuts(value);
                    next.push(value);
                    if (keep & 1) {
                        next.push(a);
                        covered = covered | search.cuts(a);
                    }
                    if (keep & 2) {
                        next.push(b);
                        covered = covered | search.cuts(b);
                    }
                    result.push_back({next, covered ^ search.targetCuts});
                }
            }
        }
    }
    return result;
}

std::string hex(uint64_t value, unsigned digits) {
    std::ostringstream out;
    out << std::setw(digits) << std::setfill('0') << std::hex << value;
    return out.str();
}

std::string stripZeros(std::string value) {
    auto first = value.find_first_not_of('0');
    return first == std::string::npos ? "0" : value.substr(first);
}

struct Row {
    std::string key;
    std::string cuts;
    std::string moves;
    unsigned cutCount;
    unsigned moveCount;
};

using Packed = std::vector<std::string>;

void emitIndex(const Packed &blocks, unsigned lo, unsigned hi) {
    if (lo == hi) {
        std::cout << '0';
    } else if (lo + 1 == hi) {
        std::cout << blocks[lo];
    } else {
        unsigned mid = lo + (hi - lo) / 2;
        std::cout << "(if block < " << mid << " then ";
        emitIndex(blocks, lo, mid);
        std::cout << " else ";
        emitIndex(blocks, mid, hi);
        std::cout << ')';
    }
}

void emitFixedColumn(const std::string &name, const Packed &values, unsigned digits) {
    constexpr unsigned perBlock = 8;
    Packed blocks;
    for (unsigned lo = 0; lo < values.size(); lo += perBlock) {
        std::string block;
        for (unsigned i = std::min(lo + perBlock, unsigned(values.size())); i > lo; --i) {
            const auto &value = values[i - 1];
            block += std::string(digits - value.size(), '0') + value;
        }
        blocks.push_back("0x" + stripZeros(std::move(block)));
    }
    std::cout << "private def " << name << "Blocks (" << (blocks.size()>1 ? "block" : "_block") << " : Nat) : Nat :=\n  ";
    emitIndex(blocks, 0, blocks.size());
    std::cout << "\nprivate def " << name << " (i : Nat) : Nat := readPacked " << name << "Blocks "
              << digits << " i\n";
}

void emitColumn(const std::string &name, const std::vector<Row> &rows, std::string Row::*field) {
    constexpr unsigned perBlock = 8;
    unsigned biggest = 0;
    for (const Row &row : rows) biggest = std::max(biggest, unsigned((row.*field).size()));
    unsigned offsetDigits = perBlock * biggest < 256 ? 2 : 3;
    Packed blocks;
    for (unsigned lo = 0; lo < rows.size(); lo += perBlock) {
        std::string data;
        std::array<unsigned, perBlock + 1> offsets{};
        auto count = std::min(perBlock, unsigned(rows.size()) - lo);
        for (unsigned i = 0; i < count; ++i) offsets[i+1] = offsets[i] + (rows[lo+i].*field).size();
        for (unsigned i = count; i > 0; --i) data += rows[lo+i-1].*field;
        std::string header;
        for (unsigned i = count + 1; i > 0; --i) header += hex(offsets[i-1], offsetDigits);
        blocks.push_back("(0x" + stripZeros(header) + ", 0x" + stripZeros(data) + ")");
    }
    std::cout << "private def " << name << "Blocks (" << (blocks.size()>1 ? "block" : "_block") << " : Nat) : Nat × Nat :=\n  ";
    emitIndex(blocks, 0, blocks.size());
    std::cout << "\nprivate def " << name << " (i : Nat) : Nat := readVariable " << name << "Blocks "
              << offsetDigits << " i\n";
}

void emitLayer(unsigned fuel, const std::vector<Row> &rows, unsigned cutDigits) {
    auto n = std::to_string(fuel);
    Packed keys;
    Packed masks;
    unsigned digits = 1;
    for (const auto &row : rows) {
        keys.push_back(row.key);
        masks.push_back(row.cuts);
        digits = std::max(digits, unsigned(row.key.size()));
    }
    emitFixedColumn("f" + n + "Key", keys, digits);
    emitFixedColumn("f" + n + "Cuts", masks, cutDigits);
    emitColumn("f" + n + "Moves", rows, &Row::moves);
    std::cout << "def level" << n << " : IndexedLayer := ⟨" << rows.size() << ", "
              << "fun i => unpackKey wordDictionary 8 (f" << n << "Key i), "
              << "fun i => readCuts cutDictionary (f" << n << "Cuts i), f" << n << "Moves⟩\n\n";
}

void emitCutDictionary(const Search &search, const std::vector<unsigned> &globalCuts) {
    std::cout << "private def cutDictionary : List Cut := [";
    for (unsigned j = 0; j < globalCuts.size(); ++j) {
        if (j) std::cout << ", ";
        auto [p,q] = search.comparisons[globalCuts[j]];
        std::cout << "⟨" << p << ", " << q << "⟩";
    }
    std::cout << "]\n";
}
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    std::string_view pin = argv[1];
    if (pin != "0" && pin != "2") return 2;
    std::string mode = argc > 2 ? argv[2] : "";
    if (!mode.empty() && mode != "--full" && mode != "--sample") return 2;
    Word target = pin == "0" ? 0xeaa8a880U : 0xeeeaeaa8U;
    std::string ns = "Certificate46868.IndexedSearch.Pin" + std::string(pin);
    Search search(target, true);
    State root;
    root.fuel = 8;
    for (Word w : {0xaaaaaaaaU, 0xccccccccU, 0xf0f0f0f0U, 0xff00ff00U, 0xffff0000U})
        root.push(normal(w));
    root.sort();
    if (search.solve(root) || search.stopped) return 1;
    assert(search.permutations.size() == (pin == "0" ? 24 : 6));
    unsigned stride = search.permutations.size() <= 8 ? 8 : 32;

    std::array<std::vector<State>, 9> states;
    std::set<Word> wordSet;
    for (const State &state : search.failed) states.at(state.fuel).push_back(state);
    for (const State &state : search.failed)
        wordSet.insert(state.wires.begin(), state.wires.begin() + state.width);
    std::unordered_map<Word, unsigned> ids;
    Packed dictionary {"0"};
    for (Word w : wordSet) {
        ids.emplace(w, dictionary.size());
        dictionary.push_back(hex(w, 1));
    }
    assert(dictionary.size() < 4096 && search.comparisons.size() < 256);
    std::vector<unsigned> globalCuts = Search::witnessCover(search.rejectionWitnesses);
    assert(globalCuts.size() <= 76);
    unsigned cutDigits = (globalCuts.size() + 3)/4;
    CutSet allowed;
    std::unordered_map<unsigned, unsigned> cutIds;
    for (unsigned i = 0; i < globalCuts.size(); ++i) {
        allowed.set(globalCuts[i]);
        cutIds.emplace(globalCuts[i], i);
    }
    std::unordered_map<State, unsigned, StateHash> indexes;
    for (auto &layer : states) {
        std::sort(layer.begin(), layer.end(), [](const State &a, const State &b) {
            if (a.width != b.width) return a.width < b.width;
            for (unsigned i = a.width; i > 0; --i)
                if (a.wires[i - 1] != b.wires[i - 1]) return a.wires[i - 1] < b.wires[i - 1];
            return false;
        });
        for (unsigned i = 0; i < layer.size(); ++i) indexes.emplace(layer[i], i);
    }

    std::array<std::vector<Row>, 9> rows;
    for (unsigned fuel = 3; fuel <= 8; ++fuel) {
        size_t totalCuts = 0;
        size_t totalMoves = 0;
        unsigned maxCuts = 0;
        unsigned maxMoves = 0;
        for (const State &state : states[fuel]) {
            auto variants = enumerate(search, state);
            Witnesses invalid;
            for (const auto &v : variants) {
                if (v.missed == CutSet{}) continue;
                CutSet local = v.missed;
                for (unsigned k = 0; k < local.limbs.size(); ++k) local.limbs[k] &= allowed.limbs[k];
                assert(local != CutSet{});
                invalid.insert(local);
            }
            auto witnesses = Search::witnessCover(invalid);
            uint64_t low = 0, high = 0;
            for (unsigned c : witnesses) {
                unsigned position = cutIds.at(c);
                if (position < 64) low |= uint64_t{1} << position;
                else high |= uint64_t{1} << (position-64);
            }
            std::string cutHex = hex(high, 3) + hex(low, 16);
            std::vector<unsigned> moves;
            for (const auto &v : variants) {
                if (v.missed != CutSet{}) {
                    assert(std::any_of(witnesses.begin(), witnesses.end(), [&](unsigned c) { return v.missed.contains(c); }));
                    continue;
                }
                bool found = false;
                for (unsigned p = 0; p < search.permutations.size(); ++p) {
                    State dest = v.next;
                    for (unsigned i = 0; i < dest.width; ++i) dest.wires[i] = search.permutations[p](dest.wires[i]);
                    dest.sort();
                    if (const auto lookup = indexes.find(dest); lookup != indexes.end()) {
                        unsigned hint = 1 + stride * lookup->second + p;
                        assert(hint <= 65535);
                        moves.push_back(hint);
                        found = true;
                        break;
                    }
                }
                assert(found);
            }
            std::string moveHex;
            for (auto it = moves.rbegin(); it != moves.rend(); ++it) moveHex += hex(*it, 4);
            std::string key;
            for (unsigned i = state.width; i > 0; --i) key += hex(ids.at(state.wires[i-1]), 3);
            rows[fuel].push_back({stripZeros(key), stripZeros(cutHex), moves.empty() ? "" : stripZeros(moveHex),
                                  unsigned(witnesses.size()), unsigned(moves.size())});
            totalCuts += witnesses.size();
            totalMoves += moves.size();
            maxCuts = std::max(maxCuts, unsigned(witnesses.size()));
            maxMoves = std::max(maxMoves, unsigned(moves.size()));
        }
        if (mode.empty()) {
            std::cout << fuel << " rows=" << rows[fuel].size() << " cuts=" << totalCuts << " max=" << maxCuts
                      << " moves=" << totalMoves << " max=" << maxMoves << '\n';
        }
        assert(totalMoves == search.layers[fuel].branches);
    }

    if (mode == "--full") {
        std::cout << "\nnamespace " << ns << "\n\ndef goal : W := " << search.goal << "\n\n";
        emitFixedColumn("wordDictionary", dictionary, 8);
        emitCutDictionary(search, globalCuts);
        for (unsigned fuel = 3; fuel <= 8; ++fuel) emitLayer(fuel, rows[fuel], cutDigits);
        std::cout << "def fullLayers : Nat → IndexedLayer\n";
        for (unsigned fuel = 3; fuel <= 8; ++fuel) std::cout << "  | " << fuel << " => level" << fuel << '\n';
        std::cout << "  | _ => emptyLayer\n\nend " << ns << '\n';
    }

    if (mode == "--sample") {
        if (argc != 4) return 2;
        unsigned fuel = std::stoul(argv[3]);
        if (fuel < 3 || fuel > 8) return 2;
        auto &parents = rows[fuel];
        std::vector<Row> selected;
        selected.push_back(*std::max_element(parents.begin(), parents.end(),
            [](const auto &a, const auto &b) { return a.moveCount < b.moveCount; }));
        selected.push_back(*std::min_element(parents.begin(), parents.end(),
            [](const auto &a, const auto &b) { return a.moveCount < b.moveCount; }));
        if (auto it = std::find_if(parents.begin(), parents.end(),
                [](const auto &row) { return row.moveCount > 0 && row.moveCount < 5; }); it != parents.end())
            selected.push_back(*it);
        std::cout << "\nnamespace " << ns << "\n\ndef goal : W := " << search.goal << "\n\n";
        emitFixedColumn("wordDictionary", dictionary, 8);
        emitCutDictionary(search, globalCuts);
        auto &prior = rows[fuel - 1];
        if (prior.empty()) {
            std::cout << "def preceding : IndexedLayer := emptyLayer\n\n";
        } else {
            emitColumn("precedingKey", prior, &Row::key);
            std::cout << "def preceding : IndexedLayer := ⟨" << prior.size() <<
                ", fun i => unpackKey wordDictionary 8 (precedingKey i), fun _ => [], fun _ => 0⟩\n\n";
        }
        emitLayer(fuel, selected, cutDigits);
        std::cout << "def exampleFuel : Nat := " << fuel << '\n';
        std::cout << "def exampleLayer : IndexedLayer := level" << fuel << '\n';
        std::cout << "def exampleEdges : List Nat := [";
        for (unsigned i = 0; i < selected.size(); ++i) {
            if (i) std::cout << ", ";
            std::cout << selected[i].moveCount;
        }
        std::cout << "]\n\nend " << ns << '\n';
    }
}
