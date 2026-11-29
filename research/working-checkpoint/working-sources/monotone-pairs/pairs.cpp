#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
constexpr unsigned InputCount = 6;
constexpr unsigned Layers = 11;

struct Gate {
    unsigned left;
    unsigned right;
    bool disjunctive;
};

struct Node {
    Word value;
    Gate gate;
};

struct Child {
    unsigned id;
    Word cover;
};

class Catalog {
public:
    Catalog() {
        for (unsigned input = 0; input < InputCount; ++input) {
            Word value = 0;
            for (unsigned assignment = 0; assignment < 64; ++assignment)
                if ((assignment >> input) & 1) value |= Word{1} << assignment;
            insert(0, value, {});
        }
    }

    void build() {
        for (unsigned cost = 1; cost < Layers; ++cost) {
            for (unsigned l = 0; 2 * l + 1 <= cost; ++l) {
                unsigned r = cost - l - 1;
                for (unsigned i = 0; i < layer[l].size(); ++i) {
                    unsigned left = layer[l][i];
                    unsigned first = l == r ? i + 1 : 0;
                    for (unsigned j = first; j < layer[r].size(); ++j) {
                        unsigned right = layer[r][j];
                        Word a = nodes[left].value, b = nodes[right].value;
                        insert(cost, a & b, {left, right, false});
                        insert(cost, a | b, {left, right, true});
                    }
                }
            }
            std::cerr << cost << ' ' << layer[cost].size() << '\n';
        }
    }

    void answer(unsigned task, Word target, unsigned budget) const {
        for (bool use_or : {true, false}) {
            Word active = use_or ? target : ~target;
            Word extreme = extreme_set(active, use_or);
            std::vector<Child> children;
            for (unsigned id = 0; id < nodes.size(); ++id) {
                Word part = use_or ? nodes[id].value : ~nodes[id].value;
                if ((part & ~active) != 0 || (part & extreme) == 0) continue;
                children.push_back({id, part & extreme});
            }
            std::sort(children.begin(), children.end(), [](const Child& a, const Child& b) {
                auto aa = __builtin_popcountll(a.cover), bb = __builtin_popcountll(b.cover);
                return aa > bb || (aa == bb && a.id < b.id);
            });
            unsigned tested = 0;
            for (const Child& a : children) {
                Word missing = extreme & ~a.cover;
                if (missing == 0 && submit(task, target, budget, a.id, a.id, use_or)) return;
                for (const Child& b : children) {
                    if (b.id <= a.id || (missing & ~b.cover) != 0) continue;
                    if (++tested > 200000) break;
                    Word left = nodes[a.id].value, right = nodes[b.id].value;
                    if ((use_or ? left | right : left & right) != target) continue;
                    if (submit(task, target, budget, a.id, b.id, use_or)) return;
                }
                if (tested > 200000) break;
            }
        }
    }

private:
    std::unordered_map<Word, unsigned> ids;
    std::vector<Node> nodes;
    std::array<std::vector<unsigned>, Layers> layer;

    void insert(unsigned cost, Word value, Gate gate) {
        if (ids.emplace(value, nodes.size()).second) {
            layer[cost].push_back(nodes.size());
            nodes.push_back({value, gate});
        }
    }

    static Word extreme_set(Word active, bool increasing) {
        Word result = 0;
        for (unsigned row = 0; row < 64; ++row) {
            if (((active >> row) & 1) == 0) continue;
            bool extreme = true;
            for (unsigned i = 0; i < InputCount; ++i) {
                bool set = ((row >> i) & 1) != 0;
                if (increasing == set && ((active >> (row ^ (1u << i))) & 1))
                    extreme = false;
            }
            if (extreme) result |= Word{1} << row;
        }
        return result;
    }

    unsigned emit(unsigned id, std::vector<Gate>& gates,
                  std::unordered_map<unsigned, unsigned>& wires) const {
        if (id < InputCount) return id;
        auto known = wires.find(id);
        if (known != wires.end()) return known->second;
        Gate source = nodes[id].gate;
        unsigned left = emit(source.left, gates, wires);
        unsigned right = emit(source.right, gates, wires);
        unsigned output = InputCount + gates.size();
        gates.push_back({left, right, source.disjunctive});
        wires[id] = output;
        return output;
    }

    bool submit(unsigned task, Word target, unsigned budget, unsigned left, unsigned right,
                bool use_or) const {
        std::vector<Gate> gates;
        std::unordered_map<unsigned, unsigned> wires;
        unsigned a = emit(left, gates, wires);
        unsigned output = a;
        if (left != right) {
            unsigned b = emit(right, gates, wires);
            output = InputCount + gates.size();
            gates.push_back({a, b, use_or});
        }
        if (gates.size() > budget) return false;
        std::cout << task << ' ' << target << ' ' << output;
        for (auto g : gates)
            std::cout << ' ' << (g.disjunctive ? "or" : "and") << ' ' << g.left << ' ' << g.right;
        std::cout << '\n';
        return true;
    }
};

int main() {
    Catalog catalog;
    catalog.build();
    unsigned task, budget;
    Word target;
    while (std::cin >> task >> target >> budget) catalog.answer(task, target, budget);
}
