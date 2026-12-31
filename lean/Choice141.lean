import BothTables
namespace Strip
open Tiles
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def choice141 : Groups := [[1, 31, 41, 46, 56, 66, 76, 91, 111], [6, 21, 51, 81, 96, 101, 121, 126, 136], [11, 16, 26, 71, 86, 106, 131, 146]]

theorem option141 : Near.layout choice141 ([141]::banned)=true := by decide +kernel

#print axioms option141
end Strip
