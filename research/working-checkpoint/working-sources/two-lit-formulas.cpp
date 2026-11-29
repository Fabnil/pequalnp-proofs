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
    Catalog() : inputs(6), universe((Table{1} << 21) - 1),
          formulas(universe + 1), costs(universe + 1, -1), layers(1) {
        for (int v = 0; v != inputs; ++v) {
            Table table = 0;
            int bit = 0;
            for (int i = 0; i < inputs; ++i) {
                for (int j = i; j < inputs; ++j, ++bit) {
                    if (i == v || j == v) table |= Table{1} << bit;
                }
            }
            insert(table, {'i', Table(v), 0}, 0);
        }
    }

    void extend(int limit) {
        for (int size = 1; size <= limit; ++size) {
            layers.emplace_back();
            for (Table a : layers[size - 1]) insert(universe ^ a, {'n', a, a}, size);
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
        if (budget > 0 && costs[universe ^ target] >= 0) {
            std::vector<Gate> negated;
            std::unordered_map<Table, int> wires;
            const int input = emit(universe ^ target, negated, wires);
            if (int(negated.size()) < budget) {
                const int output = inputs + negated.size();
                negated.push_back({'n', input, input});
                print(id, target, budget, output, negated);
                return;
            }
        }
        if (budget >= 1 && !shared_root(id, target, budget, 'o')) {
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
    if (argc != 2) return EXIT_FAILURE;
    const int limit = std::stoi(argv[1]);
    if (limit < 0 || limit > 8) return EXIT_FAILURE;
    Catalog catalog;
    catalog.extend(limit);
    Table table;
    int id, budget;
    while (std::cin >> id >> table >> budget) catalog.answer(id, table, budget);
}
