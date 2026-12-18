import Sanri.EndoscopyTariff
import Sanri.ExamChecks

namespace Sanri.MedicalFee.Endoscopy
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)
open PhysiologicalExaminations (AgeGroup additionRate)

inductive Window where
  | ordinary | holiday | afterHours | midnight | special
  deriving DecidableEq

inductive Side where
  | left | right
  deriving DecidableEq

inductive Evidence where
  | digestiveGuide | mediaFee | derivedOnly | multipleMethods | principalMethod | simultaneousProcedure | relatedInjectionToday
  | adjacentContinuous | principal | biopsy | separateFluoroscopy | separateImaging | photo
  | dye | dyeFee | disinfected | sedated | monitored | anesthesiaMisallocated | anestheticOutsideD500
  | ultrasound | emergency | convenience | eligibleVisitImmediately | promptAfterEssentialTests
  | qualifyingStart | nightEarlyFee | specialFacilityAndTime | a000Time
  | withD298 | approvedFluAnalysis | fluDiagnosis | physicianUrgent | specimenEmergency | rapid
  | antigenInCourse | covidAnalysisFee | priorSeries | wholeRegion | swallowImpaired
  | coloredWaterDirect | threeIndicators | multipleEnt | simultaneousLavage | diagnosticFluid
  | catheterNoScope | ventilator | bilateralDiffuse | pneumoniaCulture | thoracicIndication
  | ink | directSterileMark | iodine | superficialCancer | magnifying | narrow | contrast
  | contrastBundledFee | duct | poweredFin | approvedIndication | symptoms | multipleSmall
  | capsuleThenConfirmOrTreat | insertionAid | cannotSwallowOrRetained | approvedOrCertified
  | oralDuodenal | placementGuide | separateStomach | stenosis | matchingContrastBeforeCapsule
  | simultaneousRectal | anusOnly | brushSmear | brushSection | n004 | n000
  | needed | failedCecum | organicDifficulty | physicalDifficulty | hypertension3 | copd
  | severeObesityComorbidity | sixMonthsFailed | radiographicLongColon | romeIV | imageAttached
  | bothColonMethods | fiberDate | difficultyReason | balloon | insufflationFee | simultaneousAbdominal
  | soft | hard | jellyIndicatedUsed | drugOutsideD500 | indigo | functionBilled | splitUrethra
  | onlyOneOrgan | cis | treatmentPlan | simultaneousUreter | cystoscopyFee | fiberSearch
  | splitSides | splitToPelvis | bleedingPerfusion | infusionFee | bundledVesselFee | monitoringFee
  | bundledCatheterFee | xrayFilm | e400 | xrayDiagnosis | sutureFee
  deriving DecidableEq

structure Team where
  fullTimeDigestiveYears : Nat
  retentionReady : Bool
  fullTimePediatricAnesthesiaSedation : Bool
  validOnServiceDate : Bool

-- 同一患者の当月既実施。準用は準用先の項へ正規化済み。
structure Facts where
  item : Tariff
  age : AgeGroup
  years : Nat
  evidence : List Evidence
  sides : List Side
  priorOut : List Tariff
  priorIn : List Tariff
  priorVesselClaims : Nat
  priorColonClaims : Nat
  extras : List Extra
  window : Window
  elapsedMinutes : Nat
  onsetMinutes : Nat
  filmYen : Nat
  biopsiesBilled : Nat
  team : Option Team
  systolic : Nat
  fevRatioBelow70 : Bool
  bmiAtLeast35 : Bool
  lvefBelow40 : Bool

def Facts.has (f : Facts) (e : Evidence) := f.evidence.contains e
def Facts.add (f : Facts) (e : Extra) := f.extras.contains e

def unilateral (t : Tariff) := [Tariff.joint,.jaw,.pelvis].contains t

def same (a b : Tariff) := a == b ||
  (a.rate.division == "D313" && b.rate.division == "D313" && a.rate.number == 1 && b.rate.number == 1)

def repeated (f : Facts) := f.item != .vessel && (f.priorOut ++ f.priorIn).any (same f.item)

def timed (f : Facts) := f.window != .ordinary
def timingRate : Window → Nat
  | .ordinary => 0
  | .holiday | .midnight => 8
  | .afterHours | .special => 4

def component : Tariff → PhysiologicalExaminations.Component
  | .influenza => .pharyngealImageAnalysisForInfluenza
  | .catheter => .lungLiverPancreasCatheterTests
  | _ => .ordinary

-- 枝区分を通則2の列挙された検査本体と混同しない。
def ageRate (f : Facts) :=
  if f.age == .threeToUnderSix && [Tariff.patency,.pouch,.rigid].contains f.item then 0
  else additionRate f.age f.item.rate.code (component f.item)

theorem listedRate (f : Facts) (h : f.item ∉ [Tariff.patency,.pouch,.rigid]) :
    ageRate f = additionRate f.age f.item.rate.code (component f.item) := by
  simp [ageRate, h]

def units (f : Facts) := if unilateral f.item then f.sides.length else 1

def scheduled (f : Facts) :=
  f.item.rate.points * units f + (f.extras.map Extra.points).sum

def reduced (f : Facts) := scheduled f * (if repeated f then 9 else 10)

-- 十分点×十分率から点に四捨五入した後、十分点に戻す。
def roundedAddition (f : Facts) (rate : Nat) := ((reduced f * rate + 50) / 100) * 10

def film (f : Facts) := if f.has .photo then f.filmYen else 0

abbrev Check := ExamCheck Facts

def n (d i page : String) (p : Facts → Bool) : Check :=
  ⟨"notice/" ++ d ++ "/paragraph/" ++ i, notice ("PDF" ++ page ++ "頁 " ++ d ++ "(" ++ i ++ ")"),
    fun f => f.item.rate.division != d || p f⟩

def note (d i page : String) (p : Facts → Bool) : Check :=
  ⟨"primary/" ++ d ++ "/note/" ++ i, primary ("PDF" ++ page ++ "頁 " ++ d ++ "注" ++ i),
    fun f => f.item.rate.division != d || p f⟩

def common (i : Nat) (p : Facts → Bool) : Check :=
  let page := if i <= 8 then "439" else "440"
  ⟨"notice/ch2-part3-section3-subsection12/general/" ++ toString i,
    notice ("PDF" ++ page ++ "頁 内視鏡共通(" ++ toString i ++ ")"), p⟩

def allowed (t : Tariff) : List Extra :=
  match t with
  | .influenza => [.emergency]
  | .bronchus => [.lavage]
  | .esophagus => [.ink,.narrow]
  | .stomach => [.ink,.narrow,.contrast,.duct]
  | .smallCapsule | .colonCapsule => [.placement]
  | .smallOther | .rectalFiber => [.ink]
  | .sigmoid | .transverse => [.ink,.narrow]
  | .ascending => [.ink,.narrow,.balloon]
  | .flexible | .rigid => [.narrow]
  | .catheter => [.newborn,.infant]
  | _ => []

def generalChecks : List Check := [
  ⟨"primary/ch2-part3/general/5", primary "PDF173頁 第3部通則5", fun f =>
    unilateral f.item || !f.has .splitSides⟩,
  ⟨"notice/ch2-part3/general/3", notice "PDF325頁 第3部3", fun f => !f.has .mediaFee⟩,
  ⟨"notice/ch2-part3/general/12", notice "PDF327頁 第3部12", fun f => !f.has .derivedOnly⟩,
  ⟨"notice/ch2-part3/general/14", notice "PDF327頁 第3部14", fun f =>
    !f.has .multipleMethods || f.has .principalMethod⟩,
  ⟨"primary/ch2-part3/general/1", primary "PDF173頁 第3部通則1", fun f =>
    f.extras.all (allowed f.item).contains && f.extras.Nodup &&
    (!unilateral f.item || (!f.sides.isEmpty && f.sides.Nodup))⟩,
  ⟨"primary/ch2-part3-section3-subsection12/general/5", primary "PDF207–208頁 内視鏡通則5イ〜ニ",
    fun f => !timed f || (f.has .emergency && ![Tariff.influenza,.vessel,.catheter].contains f.item &&
      (f.window == .special) == f.has .specialFacilityAndTime)⟩,
  common 4 fun f => !timed f || !f.has .convenience,
  common 4 fun f => !timed f || f.has .eligibleVisitImmediately ||
    (f.has .promptAfterEssentialTests && f.has .qualifyingStart && f.elapsedMinutes <= 480),
  common 6 fun f => !timed f || (f.has .a000Time && !f.has .nightEarlyFee),
  common 8 fun f => !f.has .anesthesiaMisallocated,
  common 9 fun f => !f.has .anestheticOutsideD500,
  common 10 fun f => !f.has .simultaneousProcedure,
  common 11 fun f => !f.has .relatedInjectionToday,
  common 12 fun f => f.biopsiesBilled == (if f.has .biopsy then 1 else 0),
  common 12 fun f => !f.has .adjacentContinuous || f.has .principal,
  common 12 fun f => !f.has .separateFluoroscopy,
  common 12 fun f => !f.has .photo || !f.has .separateImaging || f.item == .patency,
  common 13 fun f => !f.has .dye || (f.add .ink && !f.has .dyeFee),
  common 14 fun f => f.has .disinfected,
  common 15 fun f => !f.has .sedated || f.has .monitored]

def upperChecks : List Check := [
  n "D296-2" "unnumbered" "440" fun f => !f.has .withD298,
  note "D296-3" "unnumbered/1" "208" fun f => !f.add .emergency ||
    (f.has .emergency && !f.has .specimenEmergency && !f.has .rapid),
  n "D296-3" "1" "440" fun f => f.years >= 6 && f.has .approvedFluAnalysis && f.has .fluDiagnosis,
  n "D296-3" "2" "440" fun f => f.onsetMinutes <= 2880,
  n "D296-3" "3" "440–441" fun f => !f.add .emergency || (f.has .physicianUrgent && f.has .a000Time),
  n "D296-3" "4" "441" fun f => !f.add .emergency || (!f.has .nightEarlyFee &&
    !f.has .specimenEmergency && !f.has .rapid),
  n "D296-3" "5" "441" fun f => !f.has .antigenInCourse,
  ⟨"notice/D296-3/paragraph/6",
    ⟨.notification,"保医発0529第2号","2026-06-01適用","PDF3頁 5、22頁 D296-3(6)",
      .checkedAgainstSource,some "https://kouseikyoku.mhlw.go.jp/kantoshinetsu/080608_009.pdf"⟩,
    fun f => f.item != .influenza || !f.has .covidAnalysisFee⟩,
  n "D298" "unnumbered" "441" fun f => f.has .wholeRegion && !f.has .priorSeries,
  n "D298-2" "1" "441" fun f => f.has .swallowImpaired && f.has .coloredWaterDirect && f.has .threeIndicators,
  ⟨"notice/D298-2/paragraph/2", notice "PDF441頁 D298-2(2)", fun f =>
    ![Tariff.olfactory,.swallow,.larynx].contains f.item || !f.has .multipleEnt || f.has .principal⟩,
  note "D302" "unnumbered/1" "208" fun f => f.add .lavage == f.has .simultaneousLavage,
  n "D302" "unnumbered" "441" fun f => !f.add .lavage || f.has .diagnosticFluid,
  n "D302-2" "1" "441" fun f => f.has .catheterNoScope,
  n "D302-2" "2" "441" fun f => f.has .ventilator && f.has .bilateralDiffuse && f.has .pneumoniaCulture,
  n "D304" "unnumbered" "441" fun f => f.has .thoracicIndication]

def ink (f : Facts) := f.add .ink == (f.has .ink || f.has .dye ||
  (f.item == .esophagus && f.has .iodine))

def narrow (f : Facts) := f.add .narrow == (f.has .magnifying && f.has .narrow)

def staffed (f : Facts) := f.team.any fun t =>
  t.fullTimeDigestiveYears >= 5 && t.retentionReady && t.validOnServiceDate

def placement (f : Facts) := !f.add .placement || (!f.has .separateStomach &&
  f.has .cannotSwallowOrRetained && f.has .approvedOrCertified && f.has .oralDuodenal &&
  (f.years >= 15 || f.team.any (·.fullTimePediatricAnesthesiaSedation)) &&
  f.has .placementGuide && f.has .symptoms)

def smallException (f : Facts) := f.has .capsuleThenConfirmOrTreat &&
  [Tariff.smallCapsule,.smallBalloon,.spiral].contains f.item

def smallMain (f : Facts) := !f.has .multipleSmall || f.has .principal

def burden (f : Facts) :=
  (f.has .hypertension3 && f.systolic >= 160) || (f.has .copd && f.fevRatioBelow70) ||
  (f.has .sixMonthsFailed && f.bmiAtLeast35 && f.has .severeObesityComorbidity) ||
  f.lvefBelow40 || (f.has .radiographicLongColon && f.has .romeIV && f.has .imageAttached)

-- 推奨の実施状況。点数の必要条件には含めない。
def recommendations : List (Rule Facts Bool) :=
  [n "D306" "4" "442" (·.has .digestiveGuide),
   n "D308" "unnumbered" "442" (·.has .digestiveGuide),
   n "D309" "unnumbered" "442" (·.has .digestiveGuide),
   n "D310" "4" "442" (·.has .digestiveGuide),
   n "D312" "unnumbered" "443" (·.has .digestiveGuide),
   n "D312-2" "unnumbered" "443" (·.has .digestiveGuide),
   n "D313" "1" "443" (fun f => f.item == .colonCapsule || f.has .digestiveGuide)].map
    fun c => ⟨c.id, c.source, fun f b => b = c.test f⟩

def digestiveChecks : List Check := [
  note "D306" "1" "208" ink,
  note "D306" "2" "208" narrow,
  n "D306" "1" "441" fun f => !f.has .ink || f.has .directSterileMark,
  n "D306" "2" "441" fun f => !f.has .iodine || (f.has .superficialCancer && !f.has .dyeFee),
  n "D306" "3" "441" fun f => !f.add .narrow || (f.has .magnifying && f.has .narrow),
  note "D308" "1" "208" fun f => f.add .contrast == f.has .contrast,
  note "D308" "1" "208" fun f => !f.add .contrast || !f.has .contrastBundledFee,
  note "D308" "2" "208" ink,
  note "D308" "3" "208" fun f => f.add .duct == f.has .duct,
  note "D308" "4" "208" narrow,
  -- (3)の例外で注1の適用範囲を変更。
  note "D310" "1" "209" fun f => smallException f || smallMain f,
  note "D310" "2" "209" fun f => f.item != .smallCapsule || f.add .placement == f.has .insertionAid,
  note "D310" "3" "209" fun f => f.item != .smallOther || ink f,
  n "D310" "1" "442" fun f => f.item != .spiral || f.has .poweredFin,
  n "D310" "2" "442" fun f => f.item != .smallCapsule ||
    (staffed f && f.has .approvedIndication && f.has .symptoms),
  n "D310" "3" "442" fun f => smallMain f || smallException f,
  n "D310" "5" "442" placement,
  n "D310-2" "unnumbered" "442–443" fun f => f.has .stenosis &&
    f.has .matchingContrastBeforeCapsule && !f.has .priorSeries,
  n "D311" "1" "443" fun f => !f.has .simultaneousRectal || f.has .principal,
  n "D311" "2" "443" fun f => !f.has .anusOnly,
  n "D311" "3" "443" fun f => (!f.has .brushSmear || f.has .n004) &&
    (!f.has .brushSection || f.has .n000),
  n "D311-2" "unnumbered" "443" fun f => !f.has .simultaneousRectal || f.has .principal,
  note "D312" "unnumbered/1" "209" ink,
  note "D313" "1" "209" ink,
  note "D313" "2" "209" narrow,
  note "D313" "3" "209" fun f => f.item != .ascending || f.add .balloon == f.has .balloon,
  note "D313" "4" "209" fun f => f.item != .colonCapsule || f.add .placement == f.has .insertionAid,
  n "D313" "2" "443–444" fun f => f.item != .colonCapsule || (f.has .needed &&
    (f.has .failedCecum || f.has .organicDifficulty || (f.has .physicalDifficulty && burden f))),
  n "D313" "3" "444" fun f => !f.has .bothColonMethods ||
    f.has .failedCecum || (f.has .principal && f.priorColonClaims == 0),
  n "D313" "3" "444" fun f => !f.has .bothColonMethods || !f.has .failedCecum || f.priorColonClaims < 2,
  n "D313" "4" "444" fun f => f.item != .colonCapsule || staffed f,
  n "D313" "5" "444" fun f => f.item != .colonCapsule || (f.has .symptoms &&
    (!f.has .failedCecum || f.has .fiberDate) &&
    (!(f.has .organicDifficulty || f.has .physicalDifficulty) || f.has .difficultyReason)),
  n "D313" "6" "444" fun f => !f.add .balloon || (f.has .needed && f.has .failedCecum && f.has .symptoms),
  n "D313" "7" "444" placement,
  n "D314" "1" "444" fun f => !f.has .insufflationFee,
  ⟨"notice/D314/paragraph/2", notice "PDF444頁 D314(2)", fun f =>
    (f.item != .abdomen && f.item != .abdominalFiber) || !f.has .simultaneousAbdominal || f.has .principal⟩]

def bladder (d page : String) (soft : Bool) : List Check := [
  note d "unnumbered/1" "209" fun f => f.add .narrow == f.has .narrow,
  n d "1" page fun f => if soft then f.has .soft else f.has .hard,
  n d "2" page fun f => !f.has .jellyIndicatedUsed || !f.has .drugOutsideD500,
  n d "3" page fun f => !f.has .indigo || f.has .functionBilled,
  n d "4" page fun f => !f.has .splitUrethra && (soft || !f.has .onlyOneOrgan),
  n d "5" "445" fun f => !f.add .narrow || (f.has .cis && f.has .treatmentPlan)]

def lowerChecks : List Check := bladder "D317" "444–445" true ++ bladder "D317-2" "445" false ++ [
  ⟨"primary/D318/note/unnumbered/1", primary "PDF209頁 D318注", fun f =>
    (f.item != .ureter || !f.has .cystoscopyFee) &&
    (f.item.rate.code != 317 || !f.has .simultaneousUreter)⟩,
  n "D318" "unnumbered" "445" fun f => f.has .fiberSearch && !f.has .splitSides,
  n "D319" "unnumbered" "445" fun f => !f.has .splitToPelvis,
  n "D320" "unnumbered" "445" fun f => !f.has .bleedingPerfusion ||
    (!f.has .drugOutsideD500 && !f.has .infusionFee),
  note "D324" "1" "209" fun f => f.priorVesselClaims == 0,
  note "D324" "2" "209" fun f => !f.has .bundledVesselFee,
  n "D324" "unnumbered" "445" fun f => !f.has .monitoringFee,
  note "D325" "1" "210" fun f => (f.add .newborn == (f.age == .newborn)) &&
    (f.add .infant == (f.age == .underThreeNonNewborn)),
  note "D325" "2" "210" fun f => !f.has .priorSeries && !f.has .bundledCatheterFee,
  note "D325" "3" "210" fun f => !f.has .xrayFilm || f.has .e400,
  n "D325" "1" "445" fun f => !f.has .xrayDiagnosis,
  n "D325" "2" "445" fun f => !f.has .sutureFee]

def checks := generalChecks ++ upperChecks ++ digestiveChecks ++ lowerChecks

-- 各欄は十分点。時間帯・年齢加算の基礎と通則1・4の額を分ける。
structure Amount where
  exam : Nat
  age : Nat
  time : Nat
  ultrasound : Nat
  film : Nat
  deriving DecidableEq

def Amount.totalTenths (a : Amount) := a.exam + a.age + a.time + a.ultrasound + a.film

def eligibilityRules : List (Rule Facts Amount) := checks.map ExamCheck.rule

def baseRule (t : Tariff) : Rule Facts Amount :=
  let r := t.rate
  let path := r.division ++ (if r.number == 0 then "/heading" else "/item/" ++ toString r.number)
  ⟨"primary/" ++ path, primary ("PDF" ++ r.page ++ "頁 " ++ path ++ " 枝" ++ toString r.branch),
    fun f a => f.item = t → a.exam = reduced f⟩

def us (f : Facts) := if f.has .ultrasound then ultrasound * 10 else 0

def amounts : List (Rule Facts Amount) := [
  ⟨"primary/ch2-part3-section3-subsection12/general/1", primary "PDF207頁 内視鏡通則1",
    fun f a => a.ultrasound = us f⟩,
  ⟨"primary/ch2-part3-section3-subsection12/general/2", primary "PDF207頁 内視鏡通則2",
    fun f a => a.exam = reduced f⟩,
  ⟨"primary/ch2-part3-section3-subsection12/general/4", primary "PDF207頁 内視鏡通則4",
    fun f a => a.film = film f⟩,
  ⟨"notice/ch2-part3-section3-subsection12/general/7", notice "PDF439頁 内視鏡共通(7)",
    fun f a => a.time = roundedAddition f (timingRate f.window)⟩,
  ⟨"notice/ch2-part3-section3-subsection12/general/1", notice "PDF439頁 内視鏡共通(1)",
    fun f a => a.age = roundedAddition f (ageRate f)⟩,
  ⟨"notice/ch2-part3-section3-subsection12/general/2", notice "PDF439頁 内視鏡共通(2)",
    fun f a => a.exam = scheduled f * (if repeated f then 9 else 10)⟩,
  ⟨"primary/ch2-part3-section3/general/1", primary "PDF193頁 第3節通則1",
    fun f a => f.age = .newborn ∨ f.age = .underThreeNonNewborn →
      a.age = roundedAddition f (ageRate f)⟩,
  ⟨"primary/ch2-part3-section3/general/2", primary "PDF193–194頁 第3節通則2",
    fun f a => f.age = .threeToUnderSix → a.age = roundedAddition f (ageRate f)⟩,
  ⟨"notice/ch2-part3-section3/general/2", notice "PDF404頁 第3節2",
    fun f a => a.exam = reduced f⟩,
  ⟨"notice/ch2-part3-section3/general/3", notice "PDF404頁 第3節3",
    fun f a => a.exam = reduced f⟩,
  ⟨"notice/ch2-part3-section3/general/4", notice "PDF404頁 第3節4",
    fun f a => a.age = roundedAddition f (ageRate f) ∧ a.time = roundedAddition f (timingRate f.window)⟩]

def rules (t : Tariff) := baseRule t :: (amounts ++ eligibilityRules)

def evaluate (f : Facts) : Option Amount :=
  if checks.all (·.test f) then some ⟨reduced f, roundedAddition f (ageRate f),
    roundedAddition f (timingRate f.window), us f, film f⟩ else none

theorem iff_evaluate (f : Facts) (a : Amount) :
    Satisfies (rules f.item) f a ↔ evaluate f = some a := by
  cases a
  simp only [rules, baseRule, amounts, List.cons_append, List.nil_append, satisfies_cons,
    eligibilityRules, ExamCheck.all_iff, evaluate, reduced]
  split <;> grind

theorem determines {f : Facts} {a : Amount} (h : evaluate f = some a) :
    DeterminesAt (rules f.item) f :=
  ⟨⟨a, (iff_evaluate f a).mpr h⟩, fun x y hx hy =>
    Option.some.inj (((iff_evaluate f x).mp hx).symm.trans ((iff_evaluate f y).mp hy))⟩

def resolve (input : Option Facts) : Option (Option Amount) := do
  let f ← input
  if ([Tariff.smallCapsule,.colonCapsule].contains f.item && f.team.isNone) ||
      PhysiologicalExaminations.ageGroup f.years (f.age == .newborn) != some f.age ||
      (f.item == .colonCapsule && f.has .failedCecum &&
        (f.has .organicDifficulty || f.has .physicalDifficulty)) ||
      (f.has .dye && f.item.rate.division == "D310" && f.item != .smallOther) then none
  else some (evaluate f)

theorem determinesResolved {f : Facts} {a : Amount} (h : resolve (some f) = some (some a)) :
    DeterminesAt (rules f.item) f := by
  apply determines (a := a)
  simp [resolve] at h
  grind

structure OutsideDiagnosis where
  initialVisitDay : Bool
  seenForDisease : Bool
  otherFacilityPhotoOnly : Bool
  priorChargeForDiagnosis : Bool

def outsideRules : List (Rule OutsideDiagnosis Nat) := [
  ⟨"primary/ch2-part3-section3-subsection12/general/3", primary "PDF207頁 内視鏡通則3",
    fun f a => f.otherFacilityPhotoOnly ∧ a = outside⟩,
  ⟨"notice/ch2-part3-section3-subsection12/general/3", notice "PDF439頁 内視鏡共通(3)",
    fun f _ => f.initialVisitDay⟩,
  ⟨"notice/ch2-part3-section3-subsection12/general/12", notice "PDF440頁 内視鏡共通(12)オ",
    fun f _ => f.seenForDisease ∧ ¬f.priorChargeForDiagnosis⟩]

def diagnose (input : Option OutsideDiagnosis) : Option (Option Nat) := do
  let f ← input
  return if f.initialVisitDay && f.seenForDisease && f.otherFacilityPhotoOnly &&
    !f.priorChargeForDiagnosis then some outside else none

theorem outsideDetermines {f : OutsideDiagnosis} {a : Nat} (h : diagnose (some f) = some (some a)) :
    DeterminesAt outsideRules f := by
  simp [diagnose] at h
  simp [DeterminesAt, SatisfiableAt, UniqueAt, outsideRules, Satisfies] <;> grind

end Sanri.MedicalFee.Endoscopy
