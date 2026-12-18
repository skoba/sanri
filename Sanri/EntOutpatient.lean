import Sanri.EntTariff

namespace Sanri.MedicalFee.Ent
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)
open UltrasoundMonitoring.Outpatient (Registration)
open PhysiologicalExaminations (AgeGroup additionRate)

inductive Evidence where
  | derivedOnly | multipleMethods | mainMethod
  | splitSides | priorSeries | jisDiagnostic | societyMethod | bothEars | listeningAidTraining
  | soundproof | forkAndAudiometer | innerDifferential | tinnitusDeviceAndTest
  | aidSelected | realEarSoundField | postImplantOrExchange | withinThreeCalendarMonths
  | operationNameDateOrPlan | sleepApneaOrPsychogenic | otoscopyAndMobility | recorderInChart
  | separateOtoscopyOrMobility | eoaeOrDpoae | otherOaeInMonth | acousticTube | airflowTube | pressureTube
  | upperOrLowerDeviation | righting | spontaneousNystagmus | infraredDark | frenzelBoth
  | repositionCharged | dishElectrode | withEog | mainEng | partOfNeurological
  | swayDeviceAndDiagnosis | allTrajectoryMetrics | neededAfterStandard | vector | allVectorMetrics
  | posturalLoads | gogglesQuantitative | speechDisorder | pattern | spectrum | voiceDisorder
  | rangeStrengthAirflowDuration | chronicTonsillitisProvocation | tt | onsetAndDuration
  | injectionCharged | electric | filterDisc
  deriving DecidableEq

inductive Special where
  | caloric | quantitativeOptokinetic | quantitativeRotation | tracking | fistula
  deriving DecidableEq

inductive Platform where
  | sway | leg | force | motion
  deriving DecidableEq

structure Facts where
  item : Tariff
  age : AgeGroup
  evidence : List Evidence
  registration : Option Registration
  airHz : List Nat
  boneHz : List Nat
  noisePhon : Nat
  kinds : Nat
  priorFittings : Nat
  priorMonth : Nat
  leads : Nat
  special : List Special
  platform : List Platform
  loadKinds : List Nat

def Facts.has (f : Facts) (e : Evidence) := f.evidence.contains e
private def air (f : Facts) :=
  [250, 500, 1000, 2000, 4000, 8000].all (f.airHz.contains ·) && f.has .jisDiagnostic

private def eng (f : Facts) := f.item == .dish || f.item == .otherEng
private def sway (f : Facts) := f.platform.contains .sway

def units (f : Facts) :=
  match f.item with
  | .special => f.special.length
  | .platform => f.platform.eraseDups.length
  | _ => 1

def extra (f : Facts) :=
  if f.item == .platform then
    (if f.has .vector then vectorPoints else 0) + loadPoints * f.loadKinds.eraseDups.length
  else 0

structure Amount where
  base : Nat
  additions : Nat
  totalTenths : Nat
  deriving DecidableEq

structure Check where
  id : String
  source : SourceRef
  test : Facts → Bool

def Check.rule (c : Check) : Rule Facts Amount :=
  ⟨c.id, c.source, fun f _ => c.test f⟩

private def n (code k page : String) (test : Facts → Bool) : Check :=
  ⟨"notice/" ++ code ++ "/paragraph/" ++ k, notice ("PDF" ++ page ++ "頁 " ++ code ++ "(" ++ k ++ ")"),
    fun f => f.item.rate.division != code || test f⟩

def checks : List Check := [
  ⟨"notice/ch2-part3/general/12", notice "PDF327頁 第3部通則12", fun f => !f.has .derivedOnly⟩,
  ⟨"notice/ch2-part3/general/14", notice "PDF327頁 第3部通則14",
    fun f => !f.has .multipleMethods || f.has .mainMethod⟩,
  ⟨"primary/ch2-part3/general/5", primary "PDF173頁 第3部通則5", fun f => !f.has .splitSides⟩,
  n "D244" "1" "425" fun f => f.item != .pure || (air f && f.has .bothEars && f.has .societyMethod &&
    [250, 500, 1000, 2000, 4000].all (f.boneHz.contains ·)),
  n "D244" "2" "425" fun f => f.item != .listening || f.has .listeningAidTraining,
  n "D244" "3" "425" fun f => f.item.rate.number != 3 || (f.has .soundproof && f.noisePhon <= 30),
  n "D244" "4" "425" fun f => f.item != .air || (air f && f.boneHz.isEmpty),
  n "D244" "5" "425" fun f => f.item != .simple || (f.has .forkAndAudiometer && !f.has .priorSeries),
  n "D244" "6" "425–426" fun f => f.item != .retro || (f.kinds >= 1 && f.kinds <= 4 && !f.has .priorSeries),
  n "D244" "7" "426" fun f => f.item != .inner || (f.has .innerDifferential && !f.has .priorSeries),
  n "D244" "8" "426" fun f => f.item != .tinnitus || (f.has .tinnitusDeviceAndTest && !f.has .priorSeries),
  n "D244" "9" "426" fun f => f.item != .middle || (f.kinds >= 2 && !f.has .priorSeries),
  ⟨"primary/D244-2/note/unnumbered/1", primary "PDF202頁 D244-2注", fun f =>
    f.item.rate.division != "D244-2" || (f.priorMonth < 2 && f.priorMonth <= f.priorFittings &&
      f.registration.any fun x => x.conforms && x.filed && x.validOnServiceDate)⟩,
  n "D244-2" "1" "426" fun f => f.has .aidSelected && f.has .realEarSoundField,
  n "D244-2" "2" "426" fun f => (f.item == .later) == (f.has .postImplantOrExchange || f.priorFittings > 0),
  n "D245" "unnumbered" "426" fun f => f.has .sleepApneaOrPsychogenic ||
    (f.has .withinThreeCalendarMonths && f.has .operationNameDateOrPlan),
  n "D246" "unnumbered" "426" fun f => f.has .otoscopyAndMobility && f.has .recorderInChart &&
    !f.has .separateOtoscopyOrMobility,
  n "D247" "unnumbered" "426" fun f => (f.item != .spontaneous || !f.has .otherOaeInMonth) &&
    (f.item != .evoked || f.has .eoaeOrDpoae),
  n "D248" "unnumbered" "426" fun f => f.has .acousticTube || f.has .airflowTube || f.has .pressureTube,
  ⟨"notice/D239-3/paragraph/3", notice "PDF424頁 D239-3(3)", fun f =>
    f.item.rate.division != "D250" || !f.has .partOfNeurological⟩,
  n "D250" "1" "426" fun f => f.item != .standard || (!f.has .priorSeries &&
    (f.has .upperOrLowerDeviation || f.has .righting || f.has .spontaneousNystagmus)),
  n "D250" "2" "426–427" fun f => f.item != .special || !f.special.isEmpty,
  n "D250" "3" "427" fun f => f.item != .infrared || f.has .infraredDark,
  n "D250" "4" "427" fun f => f.item != .frenzel || (f.has .frenzelBoth && !f.has .priorSeries),
  n "D250" "5" "427" fun f => f.item.rate.number != 3 || !f.has .repositionCharged,
  n "D250" "6" "427" fun f => !eng f || !f.has .withEog || f.has .mainEng,
  n "D250" "7" "427" fun f => f.item != .platform ||
    ((!sway f || (f.has .swayDeviceAndDiagnosis && f.has .allTrajectoryMetrics &&
      f.has .neededAfterStandard)) && (!f.has .vector || (sway f && f.has .allVectorMetrics)) &&
      (f.loadKinds.isEmpty || (sway f && f.has .posturalLoads))),
  n "D250" "8" "427" fun f => f.item != .platform || !f.platform.isEmpty,
  n "D250" "9" "427" fun f => f.item != .headImpulse || f.has .gogglesQuantitative,
  n "D251" "1" "427" fun f => f.item != .acoustic ||
    (f.has .speechDisorder && (f.has .pattern || f.has .spectrum)),
  n "D251" "2" "427" fun f => f.item != .voice ||
    (f.has .voiceDisorder && f.has .rangeStrengthAirflowDuration && !f.has .priorSeries),
  n "D252" "unnumbered" "428" fun f => f.has .chronicTonsillitisProvocation,
  n "D253" "1" "428" fun f => f.item != .odor || (f.has .tt && f.kinds == 5),
  n "D253" "2" "428" fun f => f.item != .intravenous ||
    (f.has .onsetAndDuration && !f.has .injectionCharged),
  n "D254" "1" "428" fun f => !f.has .priorSeries,
  n "D254" "2" "428" fun f => f.has .electric || f.has .filterDisc]

def eligibilityRules := checks.map Check.rule

def baseRule (t : Tariff) : Rule Facts Amount :=
  let r := t.rate
  let path := r.division ++ (if r.number == 0 then "/heading" else "/item/" ++ toString r.number)
  let page := if r.division > "D250" then "203" else "202"
  ⟨"primary/" ++ path, primary ("PDF" ++ page ++ "頁 " ++ path),
    fun f a => f.item = t → a.base = r.points * units f ∧
      (eng f → f.leads > 0 ∧ ¬ f.has .priorSeries ∧
        (t == .dish) = (f.has .dishElectrode && f.leads >= 4))⟩

def extraRule : Rule Facts Amount :=
  ⟨"primary/D250/note/unnumbered/1", primary "PDF202–203頁 D250注", fun f a => a.additions = extra f⟩

-- ordinaryRate244To282 により244〜254で共通。
def total (f : Facts) (x : Nat) :=
  x * (10 + additionRate f.age 244 .ordinary)

def ageRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3/general/1", primary "PDF193頁 第3節通則1",
    fun f a => a.totalTenths = total f (a.base + a.additions)⟩

def rules (t : Tariff) := baseRule t :: extraRule :: ageRule :: eligibilityRules

def amount (f : Facts) : Amount :=
  let b := f.item.rate.points * units f
  ⟨b, extra f, total f (b + extra f)⟩

def evaluate (f : Facts) :=
  if checks.all (·.test f) && (!eng f || (f.leads > 0 && !f.has .priorSeries &&
      ((f.item == .dish) == (f.has .dishElectrode && f.leads >= 4)))) then some (amount f)
  else none
theorem iff_evaluate (f : Facts) (a : Amount) :
    Satisfies (rules f.item) f a ↔ evaluate f = some a := by
  have h : Satisfies (checks.map Check.rule) f a ↔ checks.all (·.test f) = true := by
    rw [List.all_eq_true]
    constructor
    · intro ha c hc
      exact ha c.rule (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · intro ha r hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact ha c hc
  rw [rules, eligibilityRules, satisfies_cons, satisfies_cons, satisfies_cons, h]
  cases a
  simp only [baseRule, extraRule, ageRule, evaluate, amount]
  split <;> simp_all <;> grind

theorem determines {f : Facts} {a : Amount} (h : evaluate f = some a) :
    DeterminesAt (rules f.item) f := by
  exact ⟨⟨a, (iff_evaluate f a).mpr h⟩, fun x y hx hy =>
    Option.some.inj (((iff_evaluate f x).mp hx).symm.trans ((iff_evaluate f y).mp hy))⟩

def resolve (input : Option Facts) : Option (Option Amount) := do
  let f ← input
  if (f.item.rate.division == "D244-2" && f.registration.isNone) ||
    (f.item == .special && !f.special.Nodup) then none
  else some (evaluate f)

/-- 保留・候補不成立を除いた入口からも、存在と一意性を得る。 -/
theorem determinesResolved {f : Facts} {a : Amount} (h : resolve (some f) = some (some a)) :
    DeterminesAt (rules f.item) f := by
  apply determines (a := a)
  simp [resolve] at h
  grind

end Sanri.MedicalFee.Ent
