import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Iso

set_option linter.style.longLine false

namespace Level1

open CategoryTheory

structure Signature where
  ObjGen : Type
  MorGen : Type
  dom : MorGen → ObjGen
  cod : MorGen → ObjGen

inductive RawPath (sig : Signature) : sig.ObjGen → sig.ObjGen → Type where
  | id (X : sig.ObjGen) : RawPath sig X X
  | gen (g : sig.MorGen) : RawPath sig (sig.dom g) (sig.cod g)
  | comp {X Y Z : sig.ObjGen} : RawPath sig X Y → RawPath sig Y Z → RawPath sig X Z

structure Presentation where
  sig : Signature
  Rel : {X Y : sig.ObjGen} → RawPath sig X Y → RawPath sig X Y → Prop

  inductive CatRel (P : Presentation) : {X Y : P.sig.ObjGen} → RawPath P.sig X Y → RawPath P.sig X Y → Prop where
    | refl {X Y : P.sig.ObjGen} (p : RawPath P.sig X Y) : CatRel P p p
    | symm {X Y : P.sig.ObjGen} {p q : RawPath P.sig X Y} : CatRel P p q → CatRel P q p
    | trans {X Y : P.sig.ObjGen} {p q r : RawPath P.sig X Y} : CatRel P p q → CatRel P q r → CatRel P p r
    | comp_cong  {X Y Z : P.sig.ObjGen} {p₁ p₂ : RawPath P.sig X Y} {q₁ q₂ : RawPath P.sig Y Z} : CatRel P p₁ p₂ -> CatRel P q₁ q₂ -> CatRel P (RawPath.comp p₁ q₁) (RawPath.comp p₂ q₂)
    | comp_assoc {X Y Z W : P.sig.ObjGen} {p : RawPath P.sig X Y} {q : RawPath P.sig Y Z} {r : RawPath P.sig Z W} : CatRel P (RawPath.comp (RawPath.comp p q) r ) (RawPath.comp p (RawPath.comp q r))
    | id_comp {X Y : P.sig.ObjGen} {p : RawPath P.sig X Y} : CatRel P (RawPath.comp (RawPath.id X) p) p
    | comp_id {X Y : P.sig.ObjGen} {p : RawPath P.sig X Y} : CatRel P (RawPath.comp p (RawPath.id Y)) p
    | of_rel {X Y : P.sig.ObjGen} {p q : RawPath P.sig X Y} : P.Rel p q -> CatRel P p q

structure FreeCatRel (P : Presentation) : Type where
  val : P.sig.ObjGen

def pathSetoid (P : Presentation) (X Y : P.sig.ObjGen) : Setoid (RawPath P.sig X Y) where
  r := CatRel P
  iseqv := ⟨CatRel.refl, CatRel.symm, CatRel.trans⟩

instance (P : Presentation) : SmallCategory (FreeCatRel P) where
   Hom := fun X Y => Quotient (pathSetoid P X.val Y.val)
   id := fun X => Quotient.mk (pathSetoid P _ _) (RawPath.id X.val)
   comp := Quotient.lift₂ (fun C D =>  Quotient.mk (pathSetoid P _ _ ) (RawPath.comp C D) ) (
      fun a₁ b₁ a₂ b₂ h₁ h₂=> by
      apply Quotient.sound
      apply CatRel.comp_cong
      assumption
      assumption
      )
   id_comp := by
    intro X Y f
    induction f using Quotient.ind with | _ p =>
      apply Quotient.sound
      apply CatRel.id_comp
   comp_id := by
    intro X Y f
    induction f using Quotient.ind with | _ p =>
      apply Quotient.sound
      apply CatRel.comp_id
   assoc := by
    intro W X Y Z f g h
    rcases Quotient.exists_rep f with ⟨rf,rfl⟩
    rcases Quotient.exists_rep g with ⟨rg,rfl⟩
    rcases Quotient.exists_rep h with ⟨rh,rfl⟩
    dsimp
    apply Quotient.sound
    apply CatRel.comp_assoc

universe u v

structure Interp (sig : Signature) (C : Type u) [Category.{v, u} C] where
  obj : sig.ObjGen → C
  mor : (g : sig.MorGen) → obj (sig.dom g) ⟶ obj (sig.cod g)

def evalPath {sig : Signature} {C : Type u} [Category.{v, u} C]
    (I : Interp sig C) : {X Y : sig.ObjGen} → RawPath sig X Y → (I.obj X ⟶ I.obj Y)
    | _, _, .id X => 𝟙 (I.obj X)
    | _, _, .gen g => I.mor g
    | _, _, .comp p q => (evalPath I p) ≫ (evalPath I q)

structure Model (P : Presentation) (C : Type u) [Category.{v, u} C] where
  interp : Interp P.sig C
  rel_sound : ∀ {X Y : P.sig.ObjGen} {p q : RawPath P.sig X Y}, P.Rel p q → evalPath interp p = evalPath interp q

  theorem evalPath_sound {P : Presentation} {C : Type u} [Category.{v, u} C]
       (M : Model P C) {X Y : P.sig.ObjGen} {p q : RawPath P.sig X Y}
       (h : CatRel P p q) : evalPath M.interp p = evalPath M.interp q := by
        induction h with
        | refl => rfl
        | symm hprq hpq => symm; assumption
        | trans hprq hqrr hpathpq hpathqr => rw [hpathpq]; rw [hpathqr]
        | comp_cong hp1p2 hq1q2 hpathp hpathq =>  dsimp [evalPath]; rw [hpathp,hpathq];
        | comp_assoc => dsimp[evalPath]; apply Category.assoc
        | id_comp => dsimp[evalPath]; apply Category.id_comp
        | comp_id => dsimp[evalPath]; apply Category.comp_id
        | of_rel hpq => apply M.rel_sound; assumption

def liftFunctor {P : Presentation} {C : Type u} [Category.{v, u} C]
    (M : Model P C) : FreeCatRel P ⥤ C where
      obj X := M.interp.obj X.val
      map := Quotient.lift (evalPath M.interp) (fun _ _ h => evalPath_sound M h)
      map_comp := by
        intro X Y Z f g
        induction f using Quotient.ind with | _ f =>
          induction g using Quotient.ind with | _ g =>
            dsimp
            rfl

def extractInterp {P : Presentation} {C : Type u} [Category.{v, u} C]
    (F : FreeCatRel P ⥤ C) : Interp P.sig C where
      obj := fun X => F.obj ⟨X⟩
      mor := fun g => F.map (Quotient.mk (pathSetoid P _ _) (RawPath.gen g))

lemma evalPath_extract {P : Presentation} {C : Type u} [Category.{v, u} C]
       (F : FreeCatRel P ⥤ C)  {X Y : P.sig.ObjGen} (p : RawPath P.sig X Y): evalPath (extractInterp F) p = F.map (Quotient.mk (pathSetoid P X Y) p) := by
          induction p with
          | id X => dsimp [evalPath,extractInterp]; rw [← F.map_id]; rfl
          | gen g => dsimp [evalPath,extractInterp]
          | comp p q hp hq  => dsimp [evalPath]; rw [hp,hq]; dsimp [extractInterp]; rw [← F.map_comp]; rfl

def extractModel {P : Presentation} {C : Type u} [Category.{v, u} C]
       (F : FreeCatRel P ⥤ C) : Model P C where
         interp := extractInterp F
         rel_sound := by
          intro X Y p q hpq
          rw [evalPath_extract]
          rw [evalPath_extract]
          have ht : Quotient.mk (pathSetoid P X Y) p= Quotient.mk (pathSetoid P X Y) q:= by
            apply Quotient.sound
            apply CatRel.of_rel hpq
          rw [ht]

   theorem lift_extract_map {P : Presentation} {C : Type u} [Category.{v, u} C]
       (F : FreeCatRel P ⥤ C) {X Y : FreeCatRel P} (f : X ⟶ Y) :
       (liftFunctor (extractModel F)).map f = F.map f := by
          dsimp [extractModel,liftFunctor]
          rcases Quotient.exists_rep f with ⟨a, rfl⟩
          dsimp [evalPath]
          rw [evalPath_extract]


end Level1
