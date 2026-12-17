#include <array>
#include <cassert>
#include <iostream>
#include <vector>

using Matrix = std::array<int,9>;

Matrix decode(int code) {
    Matrix r{};
    for (auto& x : r) {
        x = code % 3;
        code /= 3;
    }
    return r;
}

int encode(const Matrix& a) {
    int r = 0;
    for (auto x = a.rbegin(); x != a.rend(); ++x) r = 3 * r + *x;
    return r;
}

int determinant(const Matrix& a) {
    return (27 + a[0]*(a[4]*a[8]-a[5]*a[7])
        - a[1]*(a[3]*a[8]-a[5]*a[6]) + a[2]*(a[3]*a[7]-a[4]*a[6])) % 3;
}

struct Probe {
    std::vector<Matrix> group;
    std::array<int,19683> byCode{};
    int identity = 0;
    std::vector<std::vector<int>> cyclic;
    std::vector<int> inverse;
    std::vector<int> generation;
    int counter = 0;

    Probe() {
        byCode.fill(-1);
        for (int code = 0; code < static_cast<int>(byCode.size()); ++code) {
            auto a = decode(code);
            if (determinant(a) != 1) continue;
            byCode[code] = static_cast<int>(group.size());
            group.push_back(a);
        }
        assert(group.size() == 5616);
        identity = byCode[encode({1,0,0,0,1,0,0,0,1})];
        inverse.resize(group.size());
        generation.resize(group.size());
        cyclic.resize(group.size());
        for (int a = 0; a < static_cast<int>(group.size()); ++a) {
            auto& powers = cyclic[a];
            powers.push_back(identity);
            for (int x = a; x != identity; x = mul(x,a)) {
                powers.push_back(x);
                assert(powers.size() <= group.size());
            }
            inverse[a] = powers.back();
        }
    }

    int mul(int a, int b) const {
        Matrix r{};
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j)
                for (int k = 0; k < 3; ++k)
                    r[3*i+j] += group[a][3*i+k] * group[b][3*k+j];
        for (auto& x : r) x %= 3;
        int index = byCode[encode(r)];
        assert(index >= 0);
        return index;
    }

    bool admissiblePair(int a, int b) const {
        if (cyclic[a].size() != cyclic[b].size()) return false;
        for (int z : cyclic[b]) if (cyclic[mul(a,z)].size() != cyclic[a].size()) return false;
        for (int z : cyclic[a]) if (cyclic[mul(b,z)].size() != cyclic[b].size()) return false;
        return true;
    }

    bool cosetTest(int a, int b, int c) {
        std::vector<int> queue{identity};
        ++counter;
        generation[identity] = counter;
        for (size_t i = 0; i < queue.size(); ++i) {
            for (int z : {b,c}) {
                int h = mul(queue[i], z);
                if (generation[h] == counter) continue;
                if (cyclic[mul(a,h)].size() != cyclic[a].size()) return false;
                generation[h] = counter;
                queue.push_back(h);
            }
        }
        return true;
    }

    void run() {
        const int size = static_cast<int>(group.size());
        std::vector<std::vector<unsigned char>> adjacent(size, std::vector<unsigned char>(size));
        std::vector<std::vector<int>> higher(size);
        long long edges = 0;
        for (int a = 0; a < size; ++a) {
            if (a == identity) continue;
            for (int b = a+1; b < size; ++b) {
                if (b == identity || !admissiblePair(a,b)) continue;
                adjacent[a][b] = true;
                higher[a].push_back(b);
                ++edges;
            }
        }
        long long triangles = 0;
        long long passes = 0;
        for (int a = 0; a < size; ++a) {
            for (int b : higher[a]) {
                for (int c : higher[b]) {
                    if (!adjacent[a][c]) continue;
                    ++triangles;
                    if (cosetTest(a,b,c) && cosetTest(b,a,c) && cosetTest(c,a,b)) ++passes;
                }
            }
        }
        std::cout << "unpruned pairs " << edges << " triangles " << triangles
                  << " passes " << passes << '\n';
    }

};

int main() {
    Probe().run();
}
