import BothTables
namespace Strip
open Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def choice136 : Groups := [[1, 31, 41, 46, 56, 66, 76, 91, 111], [6, 21, 51, 81, 96, 101, 121, 126, 141], [11, 16, 26, 71, 86, 106, 131, 146]]

theorem option136 : Near.layout choice136 ([136]::banned)=true := by decide +kernel

#print axioms option136
end Strip
