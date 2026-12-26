// Reconstruct a sorted key stream from empty-height rectangles and arbitrary
// incoming boundary bits. The independent verifier still tests every lookup.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t;
using Word=uint64_t;
static_assert(std::endian::native==std::endian::little);

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    const U w=std::atoi(argv[1]);
    if (w<3 || w>8) return 2;
    const U M=1u<<(2*w), stride=M/64;
    struct Step { U digit, next; };
    std::vector<std::array<Step,4>> moves(M);
    for (U B=0;B<M;B++) for (U u=0;u<2;u++) for (U c=0;c<2;c++) {
        U carry=c, updated=0;
        for (U k=w;k-->0;) {
            U digit=(B>>(2*k))&3u, s=digit&1u, v=digit>>1;
            U out=(!s && (carry || v==u));
            U saved=(!carry && (s || v==u));
            updated|=(2*v+saved)<<(2*k);
            carry=out;
        }
        moves[B][2*u+c]={2*u+carry,updated};
    }
    // At height zero the entire horizontal arm can be prescribed.
    std::vector<Word> bits(stride,~Word{0});
    for (U h=0;h<w;h++) {
        U count=1u<<(2*h);
        std::vector<Word> next(4ul*count*stride);
        // Distinct previous A arms have disjoint sets of descendants.
        #pragma omp parallel for schedule(dynamic,16)
        for (U A=0;A<count;A++) {
            for (U j=0;j<stride;j++) {
                Word block=bits[A*stride+j];
                while (block) {
                    U B=64*j+std::countr_zero(block);
                    block&=block-1;
                    // Only the final (newest) first-arm letter is fixed to zero.
                    for (U t=0;t<(h+1==w ? 2u : 4u);t++) {
                        Step e=moves[B][t];
                        U row=4*A+e.digit;
                        next[row*stride+e.next/64]|=Word{1}<<(e.next%64);
                    }
                }
            }
        }
        bits.swap(next);
    }
    std::array<Word,8192> buffer{};
    size_t used=0, count=0;
    for (size_t i=0;i<bits.size();i++) {
        Word block=bits[i];
        while (block) {
            buffer[used++]=64*i+std::countr_zero(block);
            block&=block-1;
            count++;
            if (used==buffer.size()) {
                if (std::fwrite(buffer.data(),sizeof(Word),used,stdout)!=used) return 2;
                used=0;
            }
        }
    }
    if (std::fwrite(buffer.data(),sizeof(Word),used,stdout)!=used || std::fflush(stdout)) return 2;
    std::fprintf(stderr,"width %u, generated %zu ordered keys\n",w,count);
}
