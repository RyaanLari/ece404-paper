// Direct all-order lower certificate by a balanced cut and two prefix chains.
// Only 2 * half <= 60 vertices. No table exponential in n.
// g++ -std=c++17 -O3 -march=native width.cpp -o width
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
#include <stdexcept>
#include <chrono>
using W=std::uint64_t;
W adj[60],full;
int n,m,half,r,period;
W counts[64]={},visited=0,leaves=0,viable=0,passed=0;
std::vector<int> left,right;
static int bit(W a){return __builtin_ctzll(a);}
static int rank_until(W s,int goal){
    W piv[60]={};
    int rank=0;
    for(W a=s;a;a&=a-1){
        W row=adj[bit(a)]&~s;
        while(row){
            int j=bit(row);
            if(!piv[j]){
                piv[j]=row;
                if(++rank>goal)return rank;
                break;
            }
            row^=piv[j];
        }
    }
    return rank;
}
bool peel(W s,int k,std::vector<int>& chain){
    ++visited;
    if(k<=r){for(W a=s;a;a&=a-1)chain.push_back(bit(a));return true;}
    for(W a=s;a;a&=a-1){
        W t=s^(a&-a);
        if(rank_until(t,r)<=r&&peel(t,k-1,chain)){
            chain.push_back(bit(a));return true;
        }
    }
    return false;
}
W shift(W x){return ((x<<period)&full)|(x>>(n-period));}
int main(){
    if(!(std::cin>>n>>m>>r>>period)||n<4||n>60||n%2||r<1||r>=n/2||period<1||n%period||m<0)throw std::invalid_argument("size");
    full=(W(1)<<n)-1;half=n/2;
    for(int i=0;i<m;i++){
        int a,b;
        if(!(std::cin>>a>>b)||a<0||b>=n||a>=b||((adj[a]>>b)&1))throw std::invalid_argument("edge");
        adj[a]|=W(1)<<b;adj[b]|=W(1)<<a;
    }
    for(int i=0;i<n;i++)assert(shift(adj[i])==adj[(i+period)%n]);
    // Choose the numerically least set under graph rotations and complement.
    // Sets containing the highest vertex are already larger than their complements.
    W limit=W(1)<<(n-1);
    bool found=false;
    for(W s=(W(1)<<half)-1;s<limit;){
        ++leaves;
        bool keep=true;
        for(W t=shift(s);t!=s;t=shift(t))if(t<s||(full^t)<s){keep=false;break;}
        if(keep){
            ++viable;
            int z=rank_until(s,r);++counts[z];
            if(z<=r){
                ++passed;
                if(passed<=10)std::cerr<<"middle "<<s<<" rank "<<z<<"\n";
                left.clear();right.clear();
                if(peel(s,half,left)&&peel(full^s,half,right)){found=true;break;}
            }
        }
        // Next integer with the same weight (Gosper).
        W lo=s&-s, t=s+lo;
        s=t|(((t^s)>>2)>>bit(lo));
    }
    std::cout<<"n "<<n<<" edges "<<m<<" shift "<<period<<" cap "<<r<<" visited "<<leaves<<" representatives "<<viable<<" passing "<<passed<<" recursive "<<visited<<"\n";
    for(int i=0;i<=r;i++)if(counts[i])std::cout<<"rank "<<i<<" count "<<counts[i]<<"\n";
    if(found){
        std::cout<<"upper "<<r;
        for(int i:left)std::cout<<" "<<i;
        for(auto i=right.rbegin();i!=right.rend();++i)std::cout<<" "<<*i;
        std::cout<<"\n";
    }else std::cout<<"lower "<<r+1<<"\n";
}
