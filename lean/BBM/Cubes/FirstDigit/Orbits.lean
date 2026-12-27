import BBM.Cubes.FirstDigit.Witnesses

/-!
Each certificate lists a closed set of orbit states and one rejecting test per
state. All row certificates below are checked by Lean's kernel.
-/

namespace BBM.Cubes.FirstDigit

open Reciprocity.Eisenstein

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def ts012001 : List Trial := [
  ⟨16,0,1,1,.direct,0,2,2,false⟩,
  ⟨128,0,1,1,.direct,0,2,2,false⟩]
theorem checked012001 : correct 0 1 2 0 0 1 144 ts012001 = true := by decide +kernel

def ts012002 : List Trial := [
  ⟨16,0,1,1,.direct,0,1,2,false⟩,
  ⟨128,0,1,1,.direct,0,1,2,false⟩]
theorem checked012002 : correct 0 1 2 0 0 2 144 ts012002 = true := by decide +kernel

def ts012010 : List Trial := [
  ⟨16,1,1,1,.plus,0,1,0,true⟩,
  ⟨128,2,1,1,.plus,0,1,2,false⟩]
theorem checked012010 : correct 0 1 2 0 1 0 252 ts012010 = true := by decide +kernel

def ts012011 : List Trial := [
  ⟨16,3,1,1,.direct,0,0,2,false⟩,
  ⟨128,3,1,1,.direct,0,0,2,false⟩]
theorem checked012011 : correct 0 1 2 0 1 1 252 ts012011 = true := by decide +kernel

def ts012012 : List Trial := [
  ⟨16,4,1,1,.direct,0,2,2,false⟩,
  ⟨20,4,1,1,.direct,0,2,2,false⟩]
theorem checked012012 : correct 0 1 2 0 1 2 36 ts012012 = true := by decide +kernel

def ts012020 : List Trial := [
  ⟨16,3,1,1,.direct,0,2,2,false⟩,
  ⟨128,3,1,1,.direct,0,2,2,false⟩]
theorem checked012020 : correct 0 1 2 0 2 0 252 ts012020 = true := by decide +kernel

def ts012021 : List Trial := [
  ⟨16,4,1,1,.direct,0,1,2,false⟩,
  ⟨20,4,1,1,.direct,0,1,2,false⟩]
theorem checked012021 : correct 0 1 2 0 2 1 36 ts012021 = true := by decide +kernel

def ts012022 : List Trial := [
  ⟨16,1,1,1,.plus,0,0,0,true⟩,
  ⟨128,2,1,1,.plus,0,0,2,false⟩]
theorem checked012022 : correct 0 1 2 0 2 2 252 ts012022 = true := by decide +kernel

def ts012100 : List Trial := [
  ⟨16,5,1,1,.minus,0,2,2,false⟩,
  ⟨65,6,1,1,.direct,0,2,2,false⟩,
  ⟨97,7,1,1,.direct,0,2,2,false⟩,
  ⟨254,8,1,1,.direct,0,2,2,false⟩,
  ⟨259,9,1,1,.direct,0,2,2,false⟩,
  ⟨2,10,1,1,.direct,0,2,2,false⟩]
theorem checked012100 : correct 0 1 2 1 0 0 387 ts012100 = true := by decide +kernel

def ts012101 : List Trial := [
  ⟨16,11,1,1,.plus,0,1,0,true⟩,
  ⟨155,12,1,1,.plus,0,1,2,false⟩]
theorem checked012101 : correct 0 1 2 1 0 1 171 ts012101 = true := by decide +kernel

def ts012102 : List Trial := [
  ⟨16,13,1,1,.direct,0,0,2,false⟩,
  ⟨2,13,1,1,.direct,0,0,2,false⟩]
theorem checked012102 : correct 0 1 2 1 0 2 63 ts012102 = true := by decide +kernel

def ts012110 : List Trial := [
  ⟨16,14,1,1,.plus,0,0,0,true⟩,
  ⟨155,15,1,1,.plus,0,0,2,false⟩]
theorem checked012110 : correct 0 1 2 1 1 0 171 ts012110 = true := by decide +kernel

def ts012111 : List Trial := [
  ⟨16,16,1,1,.direct,0,2,2,false⟩,
  ⟨65,17,1,1,.direct,0,2,2,false⟩,
  ⟨97,18,1,1,.direct,0,2,2,false⟩,
  ⟨254,19,1,1,.minus,0,2,0,true⟩,
  ⟨259,20,1,1,.direct,0,2,2,false⟩,
  ⟨2,21,1,1,.direct,0,2,2,false⟩]
theorem checked012111 : correct 0 1 2 1 1 1 387 ts012111 = true := by decide +kernel

def ts012112 : List Trial := [
  ⟨16,22,1,1,.direct,0,1,2,false⟩,
  ⟨2,22,1,1,.direct,0,1,2,false⟩]
theorem checked012112 : correct 0 1 2 1 1 2 63 ts012112 = true := by decide +kernel

def ts012120 : List Trial := [
  ⟨16,23,1,1,.direct,0,1,2,false⟩,
  ⟨2,24,1,1,.direct,0,1,2,false⟩]
theorem checked012120 : correct 0 1 2 1 2 0 117 ts012120 = true := by decide +kernel

def ts012121 : List Trial := [
  ⟨16,25,1,1,.direct,0,0,2,false⟩,
  ⟨2,26,1,1,.direct,0,0,2,false⟩]
theorem checked012121 : correct 0 1 2 1 2 1 117 ts012121 = true := by decide +kernel

def ts012122 : List Trial := [
  ⟨16,27,1,1,.direct,0,2,2,false⟩,
  ⟨92,28,1,1,.direct,0,2,2,false⟩,
  ⟨151,29,1,1,.direct,0,2,2,false⟩,
  ⟨2,30,1,1,.direct,0,2,2,false⟩]
theorem checked012122 : correct 0 1 2 1 2 2 225 ts012122 = true := by decide +kernel

def ts012200 : List Trial := [
  ⟨16,16,1,1,.direct,0,1,2,false⟩,
  ⟨65,17,1,1,.direct,0,1,2,false⟩,
  ⟨97,18,1,1,.direct,0,1,2,false⟩,
  ⟨254,19,1,1,.minus,0,1,0,true⟩,
  ⟨259,20,1,1,.direct,0,1,2,false⟩,
  ⟨2,21,1,1,.direct,0,1,2,false⟩]
theorem checked012200 : correct 0 1 2 2 0 0 387 ts012200 = true := by decide +kernel

def ts012201 : List Trial := [
  ⟨16,22,1,1,.direct,0,0,2,false⟩,
  ⟨2,22,1,1,.direct,0,0,2,false⟩]
theorem checked012201 : correct 0 1 2 2 0 1 63 ts012201 = true := by decide +kernel

def ts012202 : List Trial := [
  ⟨16,14,1,1,.plus,0,2,0,true⟩,
  ⟨155,15,1,1,.plus,0,2,2,false⟩]
theorem checked012202 : correct 0 1 2 2 0 2 171 ts012202 = true := by decide +kernel

def ts012210 : List Trial := [
  ⟨16,25,1,1,.direct,0,2,2,false⟩,
  ⟨2,26,1,1,.direct,0,2,2,false⟩]
theorem checked012210 : correct 0 1 2 2 1 0 117 ts012210 = true := by decide +kernel

def ts012211 : List Trial := [
  ⟨16,27,1,1,.direct,0,1,2,false⟩,
  ⟨92,28,1,1,.direct,0,1,2,false⟩,
  ⟨151,29,1,1,.direct,0,1,2,false⟩,
  ⟨2,30,1,1,.direct,0,1,2,false⟩]
theorem checked012211 : correct 0 1 2 2 1 1 225 ts012211 = true := by decide +kernel

def ts012212 : List Trial := [
  ⟨16,23,1,1,.direct,0,0,2,false⟩,
  ⟨2,24,1,1,.direct,0,0,2,false⟩]
theorem checked012212 : correct 0 1 2 2 1 2 117 ts012212 = true := by decide +kernel

def ts012220 : List Trial := [
  ⟨16,11,1,1,.plus,0,0,0,true⟩,
  ⟨155,12,1,1,.plus,0,0,2,false⟩]
theorem checked012220 : correct 0 1 2 2 2 0 171 ts012220 = true := by decide +kernel

def ts012221 : List Trial := [
  ⟨16,13,1,1,.direct,0,2,2,false⟩,
  ⟨2,13,1,1,.direct,0,2,2,false⟩]
theorem checked012221 : correct 0 1 2 2 2 1 63 ts012221 = true := by decide +kernel

def ts012222 : List Trial := [
  ⟨16,5,1,1,.minus,0,1,2,false⟩,
  ⟨65,6,1,1,.direct,0,1,2,false⟩,
  ⟨97,7,1,1,.direct,0,1,2,false⟩,
  ⟨254,8,1,1,.direct,0,1,2,false⟩,
  ⟨259,9,1,1,.direct,0,1,2,false⟩,
  ⟨2,10,1,1,.direct,0,1,2,false⟩]
theorem checked012222 : correct 0 1 2 2 2 2 387 ts012222 = true := by decide +kernel

def ts134001 : List Trial := [
  ⟨16,31,1,1,.direct,1,0,2,false⟩,
  ⟨353,32,1,1,.direct,1,0,2,false⟩,
  ⟨475,33,5,2,.direct,1,2,2,false⟩,
  ⟨164,34,1,1,.minus,1,0,0,true⟩,
  ⟨601,35,1,1,.minus,1,0,2,false⟩,
  ⟨587,31,1,1,.direct,1,0,2,false⟩,
  ⟨250,32,1,1,.direct,1,0,2,false⟩,
  ⟨128,33,5,2,.direct,1,2,2,false⟩,
  ⟨439,36,1,1,.plus,1,0,0,true⟩,
  ⟨2,37,1,1,.plus,1,0,2,false⟩]
theorem checked134001 : correct 1 3 4 0 0 1 603 ts134001 = true := by decide +kernel

def ts134002 : List Trial := [
  ⟨16,33,1,1,.direct,1,2,2,false⟩,
  ⟨353,38,1,1,.plus,1,2,2,false⟩,
  ⟨475,39,1,1,.direct,1,2,2,false⟩,
  ⟨164,40,1,1,.direct,1,2,2,false⟩,
  ⟨601,41,1,1,.direct,1,2,2,false⟩,
  ⟨587,33,1,1,.direct,1,2,2,false⟩,
  ⟨250,42,1,1,.plus,1,2,0,true⟩,
  ⟨128,39,1,1,.direct,1,2,2,false⟩,
  ⟨439,40,1,1,.direct,1,2,2,false⟩,
  ⟨2,41,1,1,.direct,1,2,2,false⟩]
theorem checked134002 : correct 1 3 4 0 0 2 603 ts134002 = true := by decide +kernel

def ts134010 : List Trial := [
  ⟨16,43,1,1,.direct,1,0,2,false⟩,
  ⟨2,44,1,1,.plus,1,0,2,false⟩]
theorem checked134010 : correct 1 3 4 0 1 0 819 ts134010 = true := by decide +kernel

def ts134011 : List Trial := [
  ⟨16,11,1,1,.plus,3,2,0,true⟩,
  ⟨155,12,1,1,.plus,3,2,2,false⟩]
theorem checked134011 : correct 1 3 4 0 1 1 171 ts134011 = true := by decide +kernel

def ts134012 : List Trial := [
  ⟨16,45,1,1,.plus,1,1,0,true⟩,
  ⟨65,6,1,1,.direct,1,1,2,false⟩,
  ⟨97,7,1,1,.direct,1,1,2,false⟩,
  ⟨254,8,1,1,.direct,1,1,2,false⟩,
  ⟨259,9,1,1,.direct,1,1,2,false⟩,
  ⟨2,10,1,1,.direct,1,1,2,false⟩]
theorem checked134012 : correct 1 3 4 0 1 2 387 ts134012 = true := by decide +kernel

def ts134020 : List Trial := [
  ⟨16,46,1,1,.minus,1,2,2,false⟩,
  ⟨2,47,1,1,.direct,1,2,2,false⟩]
theorem checked134020 : correct 1 3 4 0 2 0 819 ts134020 = true := by decide +kernel

def ts134021 : List Trial := [
  ⟨16,16,1,1,.direct,1,1,2,false⟩,
  ⟨65,17,1,1,.direct,1,1,2,false⟩,
  ⟨97,18,1,1,.direct,1,1,2,false⟩,
  ⟨254,48,1,1,.plus,1,1,2,false⟩,
  ⟨259,20,1,1,.direct,1,1,2,false⟩,
  ⟨2,21,1,1,.direct,1,1,2,false⟩]
theorem checked134021 : correct 1 3 4 0 2 1 387 ts134021 = true := by decide +kernel

def ts134022 : List Trial := [
  ⟨16,14,1,1,.plus,3,1,0,true⟩,
  ⟨155,15,1,1,.plus,3,1,2,false⟩]
theorem checked134022 : correct 1 3 4 0 2 2 171 ts134022 = true := by decide +kernel

def ts134100 : List Trial := [
  ⟨16,49,1,1,.direct,1,0,2,false⟩,
  ⟨1244,50,1,1,.direct,1,0,2,false⟩,
  ⟨628,51,1,1,.direct,1,0,2,false⟩,
  ⟨803,52,1,1,.plus,1,0,2,false⟩,
  ⟨331,53,1,1,.direct,1,0,2,false⟩,
  ⟨947,54,1,1,.direct,1,0,2,false⟩,
  ⟨1267,55,1,1,.plus,1,0,0,true⟩,
  ⟨191,56,1,1,.direct,1,0,2,false⟩,
  ⟨1528,49,1,1,.direct,1,0,2,false⟩,
  ⟨686,50,1,1,.direct,1,0,2,false⟩,
  ⟨916,51,1,1,.direct,1,0,2,false⟩,
  ⟨1127,57,1,1,.plus,1,0,2,false⟩,
  ⟨1213,53,1,1,.direct,1,0,2,false⟩,
  ⟨983,54,1,1,.direct,1,0,2,false⟩,
  ⟨277,58,1,1,.plus,1,0,0,true⟩,
  ⟨2,56,1,1,.direct,1,0,2,false⟩]
theorem checked134100 : correct 1 3 4 1 0 0 1737 ts134100 = true := by decide +kernel

def ts134101 : List Trial := [
  ⟨7,59,1,1,.plus,5,2,0,true⟩,
  ⟨2,60,1,1,.plus,5,2,2,false⟩]
theorem checked134101 : correct 1 3 4 1 0 1 9 ts134101 = true := by decide +kernel

def ts134110 : List Trial := [
  ⟨16,61,5,2,.plus,1,2,0,true⟩,
  ⟨308,62,1,1,.plus,1,0,2,false⟩]
theorem checked134110 : correct 1 3 4 1 1 0 657 ts134110 = true := by decide +kernel

def ts134111 : List Trial := [
  ⟨16,63,1,1,.direct,1,0,2,false⟩,
  ⟨380,64,1,1,.direct,1,0,2,false⟩,
  ⟨1024,65,1,1,.direct,1,0,2,false⟩,
  ⟨2,66,5,2,.plus,1,2,2,false⟩]
theorem checked134111 : correct 1 3 4 1 1 1 1953 ts134111 = true := by decide +kernel

def ts134112 : List Trial := [
  ⟨16,11,1,1,.plus,2,1,0,true⟩,
  ⟨155,12,1,1,.plus,2,1,2,false⟩]
theorem checked134112 : correct 1 3 4 1 1 2 171 ts134112 = true := by decide +kernel

def ts134120 : List Trial := [
  ⟨16,14,1,1,.plus,2,0,0,true⟩,
  ⟨155,15,1,1,.plus,2,0,2,false⟩]
theorem checked134120 : correct 1 3 4 1 2 0 171 ts134120 = true := by decide +kernel

def ts134121 : List Trial := [
  ⟨16,61,1,1,.plus,1,2,0,true⟩,
  ⟨308,62,5,2,.plus,1,0,2,false⟩]
theorem checked134121 : correct 1 3 4 1 2 1 657 ts134121 = true := by decide +kernel

def ts134122 : List Trial := [
  ⟨16,67,1,1,.direct,1,0,2,false⟩,
  ⟨587,68,1,1,.direct,1,0,2,false⟩,
  ⟨367,69,1,1,.direct,1,0,2,false⟩,
  ⟨1289,70,1,1,.direct,1,0,2,false⟩,
  ⟨484,71,1,1,.direct,1,0,2,false⟩,
  ⟨2,72,1,1,.direct,1,0,2,false⟩]
theorem checked134122 : correct 1 3 4 1 2 2 1521 ts134122 = true := by decide +kernel

def ts134200 : List Trial := [
  ⟨16,73,1,1,.plus,1,2,0,true⟩,
  ⟨1244,74,1,1,.plus,1,2,2,false⟩,
  ⟨628,75,1,1,.direct,1,2,2,false⟩,
  ⟨803,76,1,1,.direct,1,2,2,false⟩,
  ⟨331,77,1,1,.minus,1,2,2,false⟩,
  ⟨947,78,1,1,.direct,1,2,2,false⟩,
  ⟨1267,79,1,1,.direct,1,2,2,false⟩,
  ⟨191,80,1,1,.plus,1,2,2,false⟩,
  ⟨1528,81,1,1,.minus,1,2,2,false⟩,
  ⟨686,82,1,1,.minus,1,2,0,true⟩,
  ⟨916,75,1,1,.direct,1,2,2,false⟩,
  ⟨1127,76,1,1,.direct,1,2,2,false⟩,
  ⟨1213,83,1,1,.plus,1,2,0,true⟩,
  ⟨983,78,1,1,.direct,1,2,2,false⟩,
  ⟨277,79,1,1,.direct,1,2,2,false⟩,
  ⟨2,84,1,1,.minus,1,2,0,true⟩]
theorem checked134200 : correct 1 3 4 2 0 0 1737 ts134200 = true := by decide +kernel

def ts134202 : List Trial := [
  ⟨7,59,1,1,.plus,5,2,0,true⟩,
  ⟨2,60,1,1,.plus,5,2,2,false⟩]
theorem checked134202 : correct 1 3 4 2 0 2 9 ts134202 = true := by decide +kernel

def ts134210 : List Trial := [
  ⟨16,11,1,1,.plus,2,1,0,true⟩,
  ⟨155,12,1,1,.plus,2,1,2,false⟩]
theorem checked134210 : correct 1 3 4 2 1 0 171 ts134210 = true := by decide +kernel

def ts134211 : List Trial := [
  ⟨16,85,1,1,.direct,1,2,2,false⟩,
  ⟨587,86,1,1,.direct,1,2,2,false⟩,
  ⟨367,87,1,1,.direct,1,2,2,false⟩,
  ⟨1289,88,1,1,.direct,1,2,2,false⟩,
  ⟨484,89,1,1,.direct,1,2,2,false⟩,
  ⟨2,90,1,1,.direct,1,2,2,false⟩]
theorem checked134211 : correct 1 3 4 2 1 1 1521 ts134211 = true := by decide +kernel

def ts134212 : List Trial := [
  ⟨16,61,5,2,.plus,1,2,0,true⟩,
  ⟨308,62,1,1,.plus,1,0,2,false⟩]
theorem checked134212 : correct 1 3 4 2 1 2 657 ts134212 = true := by decide +kernel

def ts134220 : List Trial := [
  ⟨16,61,1,1,.plus,1,2,0,true⟩,
  ⟨308,62,5,2,.plus,1,0,2,false⟩]
theorem checked134220 : correct 1 3 4 2 2 0 657 ts134220 = true := by decide +kernel

def ts134221 : List Trial := [
  ⟨16,14,1,1,.plus,2,0,0,true⟩,
  ⟨155,15,1,1,.plus,2,0,2,false⟩]
theorem checked134221 : correct 1 3 4 2 2 1 171 ts134221 = true := by decide +kernel

def ts134222 : List Trial := [
  ⟨16,91,1,1,.direct,1,2,2,false⟩,
  ⟨380,92,1,1,.plus,1,2,2,false⟩,
  ⟨1024,93,1,1,.direct,1,2,2,false⟩,
  ⟨2,94,1,1,.direct,1,2,2,false⟩]
theorem checked134222 : correct 1 3 4 2 2 2 1953 ts134222 = true := by decide +kernel

end BBM.Cubes.FirstDigit
