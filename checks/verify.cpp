// One canonical line per set. The two size parameters are supplied independently.
#include <bitset>
#include <iostream>
#include <sstream>
#include <string>
using namespace std;
int main(int argc, char** argv) {
    if (argc!=3) return 2;
    int n=stoi(argv[1]), want=stoi(argv[2]);
    string s;
    if (n<1 || n>5000 || want<1 || want>n || !getline(cin,s) || cin.eof() || cin.peek()!=EOF)
        return 1;
    istringstream src(s);
    ostringstream out;
    bitset<5001> mask;
    int a,b,last=0;
    if (!(src>>a>>b) || a!=n || b!=want) return 1;
    out<<n<<' '<<want;
    for(int k=0;k<want;k++) {
        int x;
        if (!(src>>x) || x<=last || x>n) return 1;
        mask.set(x);
        last=x; out<<' '<<x;
    }
    if (s!=out.str()) return 1;
    for(int d=1;5*d<n;d++){
        auto t=mask & (mask<<d) & (mask<<(2*d));
        if ((t & (t<<(3*d))).any()) return 1;
    }
    cout<<"valid\n";
}
