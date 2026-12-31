import BothTables
namespace Strip
open Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def choice146 : Groups := [[1, 31, 41, 46, 56, 66, 86, 91], [6, 26, 51, 76, 96, 101, 111, 126, 131, 136], [11, 16, 21, 71, 81, 106, 121, 141]]

theorem option146 : Near.layout choice146 ([146]::banned)=true := by decide +kernel

#print axioms option146
end Strip
