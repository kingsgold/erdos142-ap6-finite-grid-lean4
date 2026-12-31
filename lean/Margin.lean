import ThirdRoute

/- The other four column sizes, without a saturation hypothesis. If they
   sum to 91 or more then at most one of them can fall short of 23. -/
namespace Third
open Columns Saturation PairCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def Outside (s : List Nat) := column s 1 + column s 2 + column s 3 + column s 4

theorem partition {s : List Nat} (g : Good s) (n : 91≤Outside s) :
    Strip.Dense 22 s ∨ Tiles.Dense s ∨ Dense s ∨ Short.Dense s := by
  have h1 := cap allSlices s g 1
  have h2 := cap allSlices s g 2
  have h3 := cap allSlices s g 3
  have h4 := cap allSlices s g 4
  unfold Outside at n
  by_cases a : column s 1=23
  · by_cases b : column s 2=23
    · by_cases c : column s 3=23
      · exact .inr (.inr (.inr ⟨g,a,b,c,by omega⟩))
      · exact .inr (.inr (.inl ⟨g,a,b,by omega,by omega⟩))
    · exact .inr (.inl ⟨g,a,by omega,by omega,by omega⟩)
  · exact .inl ⟨g,by omega,by omega,by omega,by omega⟩

theorem classify (cut : Limit 3) {s : List Nat} (g : Good s) (n : 91≤Outside s) :
    s.length≤95 ∧ (s.length=95 → Zero.Wins22 s) := by
  rcases partition g n with d|d|d|d
  · have := Strip.sharp94.1 _ d
    exact ⟨by omega,fun _ => by omega⟩
  · exact ⟨Tiles.sharp.1 _ d,fun sz => ⟨d,sz⟩⟩
  · have := (bound cut d).1
    exact ⟨by omega,fun _ => by omega⟩
  · have := Short.sharp.1 _ d
    exact ⟨by omega,fun _ => by omega⟩

theorem left_floor (cut : Limit 3) {s : List Nat} (g : Good s) (n : 96≤s.length) :
    s.length ≤ column s 0 + 90 := by
  have eq := mass s
  by_cases big : 91≤Outside s
  · have := (classify cut g big).1
    omega
  · unfold Outside at big
    omega

def At (r : Nat) (s : List Nat) := Good s ∧ s.length=95 ∧ column s r≤4

theorem left_cases (cut : Limit 3) {s : List Nat} : At 0 s ↔ Zero.Wins22 s := by
  constructor
  · rintro ⟨g,n,small⟩
    have := mass s
    exact (classify cut g (by unfold Outside; omega)).2 n
  · intro h
    exact ⟨h.1.1,h.2,Nat.le_of_eq (Zero.dense_info h).2.1⟩

theorem album (cut : Limit 3) : Zero.Exact Zero.allPhotos 37 (At 0) := by
  obtain ⟨nd,len,each,inj,onto⟩ := Zero.thirtySeven
  exact ⟨nd,len,fun m h => (left_cases cut).mpr (each m h),inj,
    fun s h => onto s ((left_cases cut).mp h)⟩

#print axioms partition
#print axioms classify
#print axioms left_floor
#print axioms left_cases
#print axioms album
end Third
