#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

using Table = std::uint32_t;

struct Formula {
    char op = 0;
    Table left = 0;
    Table right = 0;
};

struct Gate {
    char op;
    int left;
    int right;
};

class Catalog {
public:
    Catalog(int rows, int columns, const std::vector<Gate>& prefix)
        : inputs(rows + columns), universe((Table{1} << (rows * columns)) - 1),
          formulas(universe + 1), costs(universe + 1, -1), layers(1), prefix(prefix) {
        std::vector<Table> values;
        const Table row = (Table{1} << columns) - 1;
        for (int i = 0; i < rows; ++i) {
            values.push_back(row << (columns * i));
        }
        Table column = 0;
        for (int i = 0; i < rows; ++i) {
            column |= Table{1} << (columns * i);
        }
        for (int j = 0; j < columns; ++j) {
            values.push_back(column << j);
        }
        for (auto gate : prefix) {
            const auto left = values.at(gate.left);
            const auto right = values.at(gate.right);
            values.push_back(gate.op == 'a' ? left & right : left | right);
        }
        for (Table i = 0; i < values.size(); ++i) {
            insert(values[i], {'i', i, 0}, 0);
        }
    }

    void extend(int limit) {
        for (int size = 1; size <= limit; ++size) {
            layers.emplace_back();
            for (int left_cost = 0; left_cost <= (size - 1) / 2; ++left_cost) {
                const int right_cost = size - 1 - left_cost;
                const auto& left_layer = layers[left_cost];
                const auto& right_layer = layers[right_cost];
                for (std::size_t i = 0; i < left_layer.size(); ++i) {
                    const Table left = left_layer[i];
                    const std::size_t first = left_cost == right_cost ? i + 1 : 0;
                    for (std::size_t j = first; j < right_layer.size(); ++j) {
                        const Table right = right_layer[j];
                        insert(left & right, {'a', left, right}, size);
                        insert(left | right, {'o', left, right}, size);
                    }
                }
            }
            std::cerr << size << ' ' << layers[size].size() << '\n';
        }
    }

    void answer(int id, Table target, int budget) const {
        if (target > universe || budget < 0) {
            return;
        }
        auto gates = prefix;
        if (costs[target] >= 0) {
            std::unordered_map<Table, int> wires;
            const int output = emit(target, gates, wires);
            if (int(gates.size()) <= budget) {
                print(id, target, budget, output, gates);
                return;
            }
        }
        if (prefix.empty() && budget >= 1 && !shared_root(id, target, budget, 'o')) {
            shared_root(id, target, budget, 'a');
        }
    }

private:
    static void print(int id, Table target, int budget, int output, const std::vector<Gate>& gates) {
        std::cout << id << ' ' << target << ' ' << budget << ' ' << output;
        for (auto gate : gates) {
            std::cout << ' ' << gate.op << ' ' << gate.left << ' ' << gate.right;
        }
        std::cout << '\n';
    }

    int inputs;
    Table universe;
    std::vector<Formula> formulas;
    std::vector<int> costs;
    std::vector<std::vector<Table>> layers;
    std::vector<Gate> prefix;

    bool shared_root(int id, Table target, int budget, char op) const {
        // An OR decomposes the one cells. An AND decomposes the zero cells.
        const Table active = op == 'o' ? target : universe ^ target;
        const Table polarity = op == 'o' ? 0 : universe;
        if (__builtin_popcount(active) > 13 || active == 0) {
            return false;
        }
        for (Table a = (active - 1) & active; a; a = (a - 1) & active) {
            const Table left = a ^ polarity;
            if (costs[left] < 0) {
                continue;
            }
            const Table remaining = active ^ a;
            for (Table shared = (a - 1) & a;; shared = (shared - 1) & a) {
                const Table b = remaining | shared;
                const Table right = b ^ polarity;
                if (b < a && costs[right] >= 0) {
                    std::vector<Gate> gates;
                    std::unordered_map<Table, int> wires;
                    const int l = emit(left, gates, wires);
                    if (int(gates.size()) < budget) {
                        const int r = emit(right, gates, wires);
                        if (int(gates.size()) < budget) {
                            const int output = inputs + gates.size();
                            gates.push_back({op, l, r});
                            print(id, target, budget, output, gates);
                            return true;
                        }
                    }
                }
                if (!shared) {
                    break;
                }
            }
        }
        return false;
    }

    void insert(Table truth, Formula formula, int cost) {
        if (costs[truth] < 0) {
            costs[truth] = cost;
            formulas[truth] = formula;
            layers[cost].push_back(truth);
        }
    }

    int emit(Table truth, std::vector<Gate>& gates, std::unordered_map<Table, int>& wires) const {
        const auto formula = formulas.at(truth);
        if (formula.op == 'i') {
            return formula.left;
        }
        const auto known = wires.find(truth);
        if (known != wires.end()) {
            return known->second;
        }
        const int left = emit(formula.left, gates, wires);
        const int right = emit(formula.right, gates, wires);
        const int index = inputs + gates.size();
        gates.push_back({formula.op, left, right});
        wires.emplace(truth, index);
        return index;
    }
};

int main(int argc, char** argv) {
    if (argc < 4 || (argc - 4) % 3) {
        std::cerr << "Usage: bipartite_formulas rows columns depth_in_gates [op left right]...\n";
        return EXIT_FAILURE;
    }
    const int rows = std::stoi(argv[1]);
    const int columns = std::stoi(argv[2]);
    const int limit = std::stoi(argv[3]);
    if (rows < 1 || columns < 1 || rows > 20 || columns > 20 || rows * columns > 20 ||
        limit < 0 || limit > 11) {
        return EXIT_FAILURE;
    }
    std::vector<Gate> prefix;
    for (int arg = 4; arg < argc; arg += 3) {
        const std::string op = argv[arg];
        const int left = std::stoi(argv[arg + 1]);
        const int right = std::stoi(argv[arg + 2]);
        const int available = rows + columns + prefix.size();
        if ((op != "a" && op != "o") || left < 0 || right <= left || right >= available) {
            return EXIT_FAILURE;
        }
        prefix.push_back({op[0], left, right});
    }
    Catalog catalog(rows, columns, prefix);
    catalog.extend(limit);
    Table table;
    int id, budget;
    while (std::cin >> id >> table >> budget) {
        catalog.answer(id, table, budget);
    }
}
