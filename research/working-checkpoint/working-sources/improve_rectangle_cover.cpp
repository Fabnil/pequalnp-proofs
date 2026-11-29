#include <algorithm>
#include <chrono>
#include <iostream>
#include <random>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 2;
    const int budget = std::stoi(argv[1]);
    const int duration = std::stoi(argv[2]);
    std::mt19937 random(std::stoul(argv[3]));
    const bool jointSwap = argc == 5 && std::string(argv[4]) == "joint";
    using Clock = std::chrono::steady_clock;
    const auto deadline = Clock::now() + std::chrono::seconds(duration);

    int cellCount, rectangleCount, seedSize;
    std::cin >> cellCount >> rectangleCount >> seedSize;
    std::vector<std::vector<int>> boxes(rectangleCount), options(cellCount);
    for (int i = 0; i < rectangleCount; ++i) {
        int size;
        std::cin >> size;
        boxes[i].resize(size);
        for (int &cell : boxes[i]) {
            std::cin >> cell;
            options.at(cell).push_back(i);
        }
    }
    std::vector<int> seed(seedSize);
    for (int &i : seed) std::cin >> i;
    if (!std::cin || budget < 1 || budget > seedSize) return 2;

    int record = cellCount;
    std::vector<int> elite;
    unsigned long long steps = 0;
    while (Clock::now() < deadline) {
        std::vector<int> selected = elite.empty() || random() % 4 == 0 ? seed : elite;
        std::shuffle(selected.begin(), selected.end(), random);
        selected.resize(budget);
        if (random() % 3 == 0) {
            for (int i = 0; i < budget / 3; ++i) {
                int box = random() % rectangleCount;
                if (std::find(selected.begin(), selected.end(), box) == selected.end()) {
                    selected[i] = box;
                }
            }
        }
        std::vector<int> frequency(cellCount), weight(cellCount, 1), missing;
        std::vector<int> owner(cellCount), lossPerSlot(budget), credit(budget);
        std::vector<bool> chosen(rectangleCount);
        int lastAdded = -1;
        for (int i : selected) {
            chosen[i] = true;
            for (int cell : boxes[i]) ++frequency[cell];
        }

        for (int round = 0; round < 5000; ++round) {
            if ((++steps & 511) == 0 && Clock::now() >= deadline) break;
            missing.clear();
            for (int cell = 0; cell < cellCount; ++cell) {
                if (!frequency[cell]) missing.push_back(cell);
            }
            if (static_cast<int>(missing.size()) < record) {
                record = static_cast<int>(missing.size());
                elite = selected;
                std::cerr << "uncovered " << record << " at step " << steps << '\n';
            }
            if (missing.empty()) {
                for (int i : selected) std::cout << i << '\n';
                return 0;
            }

            int remove = 0, loss = 1 << 30;
            const int start = random() % budget;
            for (int j = 0; j < budget; ++j) {
                int slot = (start + j) % budget;
                int cost = 0;
                for (int cell : boxes[selected[slot]]) {
                    if (frequency[cell] == 1) {
                        cost += weight[cell];
                        owner[cell] = slot;
                    }
                }
                lossPerSlot[slot] = cost;
                if (cost < loss) { remove = slot; loss = cost; }
            }

            const auto &candidates = options[missing[random() % missing.size()]];
            int picked = -1, gain = -(1 << 30);
            const int offset = random() % candidates.size();
            if (!jointSwap) {
                chosen[selected[remove]] = false;
                for (int cell : boxes[selected[remove]]) --frequency[cell];
            }
            for (size_t j = 0; j < std::min<size_t>(candidates.size(), 200); ++j) {
                int i = candidates[(offset + j) % candidates.size()];
                if (chosen[i]) continue;
                int score = 0;
                std::fill(credit.begin(), credit.end(), 0);
                for (int cell : boxes[i]) {
                    if (!frequency[cell]) score += weight[cell];
                    else if (jointSwap && frequency[cell] == 1) credit[owner[cell]] += weight[cell];
                }
                if (!jointSwap) {
                    if (score > gain) { picked = i; gain = score; }
                    continue;
                }
                for (int j = 0; j < budget; ++j) {
                    int slot = (start + j) % budget;
                    if (budget > 1 && selected[slot] == lastAdded) continue;
                    int net = score + credit[slot] - lossPerSlot[slot];
                    if (net > gain) { picked = i; gain = net; remove = slot; }
                }
            }
            if (picked < 0) return 2;
            if (jointSwap) {
                chosen[selected[remove]] = false;
                for (int cell : boxes[selected[remove]]) --frequency[cell];
            }
            chosen[picked] = true;
            selected[remove] = picked;
            lastAdded = picked;
            for (int cell : boxes[picked]) ++frequency[cell];
            for (int cell : missing) {
                if (!frequency[cell]) ++weight[cell];
            }
            if ((round + 1) % 500 == 0) {
                for (int &w : weight) w = 1 + w / 2;
            }
        }
    }
    for (int i : elite) std::cout << i << '\n';
    return 1;
}
