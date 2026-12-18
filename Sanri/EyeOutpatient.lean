import Sanri.PhysiologicalRemarks
import Sanri.EyeTariff

namespace Sanri.MedicalFee.Eye
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)
open UltrasoundMonitoring.Outpatient (Registration)
open PhysiologicalExaminations (AgeGroup additionRate)

inductive Evidence where
  | derivedOnly | multipleMethods | mainMethod
  | splitSides | contactPurpose | myopiaDrug | startRecorded | newlyPrescribed | stoppedNewDisease
  | nightFee | priorContactVisit | priorContactClaim | revisitOrOutpatientOnly | separateEyeClaim
  | stopLensNoPrescription | therapeuticHardLens | childTreatment | glaucomaPlanAndExams
  | retinalPlanAndExams | planoTreatment | periocularSurgery | sequelaeTreatment | otherLensException
  | individualCareNeeded
  | neurologicalSeries | ophthalmoscope | vitreousIndication | dilated | slitSpecialLensAndAllRegions
  | withVitreous | chargedFundusOrSlit | multipleCameraMethods | mainCamera | digitalStorage
  | digitalPrintCharged | convertedAnalog | wide | infantRetinalSuspicion | vascularIndication
  | withRetina3d | ordinaryCameraCharged | withAngiography | cameraCharged | photoNecessary
  | anteriorMediaRetina | repeatedSlitCharge | withOtherSlit | stainRepeat | necessaryVitalStain
  | afterBothSlit | opaqueNoFundus | fundusDisease | ergInsufficient | suspectedMacular
  | dystrophyDiagnosis | retinalSurgery | recentThreeMonths | layerAnalysis | pigmentDifferentialAndFunction
  | repeatReason | combinedAdvancedErg | mainErg | centralOrPeripheral | basicFieldOnly | extraRegionCharge
  | subjectiveOrObjective | drugBeforeAfter | bothCorrected | correctedPerformed | glasses
  | diagnosed | suspected | firstSuspectedRefraction | withRefraction | correctedCharged
  | accommodationMeasured | loadBeforeAfter | lensMeterCharged | mtfCataractK282
  | tonometry | pressureLoad | aqueousDynamics | tensilonSeries | shapeSameMonth | curvatureCharged
  | deformed | transplant | cataractSurgery | withinTwoMonths | withLensPrescription
  | adaptometer | screeningOnly | specifiedMotility | noncontact | statutoryImpairment
  | residualVisionAidAndGuidance | trainedDoctorExamAndJudgment | singleVision | stereoOrCorrespondence
  | anteriorMedia | gonioscopeIndication | frontIndication | shapeOrAngleCharged | withFront3d
  | afterFiltration | lessThanYear | strongLeakSuspicion | experiencedDoctor | sameDayK202
  | schirmerOrEquivalent | irrigationOrDye | withEng | mainEog | surgeryDecisionOrFollowup
  | keratoconusOrBullous | inflammationLaserProteinAndCells | pupilIndication | opticNerveDiagnosis
  | usualImpossible | chartSummary | plDevice | teller | bothBehavioral | mainBehavioral
  deriving DecidableEq

inductive Eyes where
  | left | right | both
  deriving DecidableEq

inductive Film where
  | unused | regular (purchaseYen developmentYen : Nat) | instant (yen : Nat)
  deriving DecidableEq

structure Facts where
  item : Tariff
  eyes : Eyes
  years : Nat
  age : AgeGroup
  evidence : List Evidence
  registration : Option Registration
  /-- コンタクト4のとき、1〜3の届出区分に該当しないことを別途確認。 -/
  registeredClass : Option Nat
  contactVisits : Nat
  allVisits : Nat
  priorMonth : Nat
  priorYear : Nat
  priorPhase : Nat
  priorMyopiaVisits : Nat
  visitKinds : Nat
  simultaneousKinds : Nat
  film : Film
  astigmatismHundredths : Nat
  periodRecord : Option PhysiologicalExaminations.PeriodRecord

def Facts.has (f : Facts) (e : Evidence) := f.evidence.contains e
private def valid (f : Facts) :=
  f.registration.any fun x => x.conforms && x.filed && x.validOnServiceDate

def contact (f : Facts) := f.item.rate.division == "D282-3"
def exception (f : Facts) :=
  f.has .stopLensNoPrescription || f.has .therapeuticHardLens || (f.years < 9 && f.has .childTreatment) ||
  f.has .glaucomaPlanAndExams || f.has .retinalPlanAndExams || f.has .planoTreatment ||
  f.has .periocularSurgery || f.has .sequelaeTreatment || f.has .otherLensException

def primaryWindow (f : Facts) :=
  !f.has .myopiaDrug || (f.priorMyopiaVisits < 2 && f.visitKinds <= 2)
def noticeWindow (f : Facts) :=
  !f.has .myopiaDrug || f.has .contactPurpose || f.has .newlyPrescribed || f.has .stoppedNewDisease ||
    (f.priorMyopiaVisits < 2 && f.simultaneousKinds <= 2)

private def perSide (t : Tariff) :=
  [Tariff.fundus, .vitreous, .perimeter, .kinetic, .staticField].contains t

def units (f : Facts) : Nat :=
  match f.item with
  | .refraction | .childRefraction => if f.has .drugBeforeAfter then 2 else 1
  | .accommodation => if f.has .loadBeforeAfter then 2 else 1
  | t => if perSide t && f.eyes == .both then 2 else 1

private def camera (f : Facts) := f.item.rate.division == "D256"
private def slit (f : Facts) := f.item == .slitBoth || f.item == .slitFront

def filmTenths (f : Facts) : Nat :=
  if (camera f && f.item != .digital) || slit f then
    match f.film with
    | .unused => 0
    | .regular price development => price + development
    | .instant price => min 160 price
  else 0

def childEligible (f : Facts) :=
  f.years < 6 && f.has .diagnosed && !f.has .glasses && f.has .correctedPerformed

def childAddition (both : Bool) := childPoints * (if both then 2 else 1)

def additions (f : Facts) :=
  match f.item with
  | .pressure => if f.has .pressureLoad || f.has .aqueousDynamics then loadPoints else 0
  | .childRefraction => if childEligible f && !f.has .recentThreeMonths then
      childAddition (f.has .drugBeforeAfter && f.has .bothCorrected) else 0
  | _ => if camera f && f.has .wide then widePoints else 0

private def combinedVision (f : Facts) :=
  f.has .glasses || f.has .firstSuspectedRefraction ||
    (f.years < 6 && f.has .suspected && !f.has .recentThreeMonths)

private def behavioral (f : Facts) :=
  (f.years < 4 || f.has .usualImpossible) && f.has .chartSummary

structure Amount where
  base : Nat
  extra : Nat
  film : Nat
  totalHundredths : Nat
  deriving DecidableEq

structure Check where
  id : String
  source : SourceRef
  test : Facts → Bool

def Check.rule (c : Check) : Rule Facts Amount :=
  ⟨c.id, c.source, fun f _ => c.test f⟩

private def p (path page : String) (test : Facts → Bool) : Check :=
  ⟨"primary/" ++ path, primary ("PDF" ++ page ++ "頁 " ++ path), test⟩

private def n (code k page : String) (test : Facts → Bool) : Check :=
  ⟨"notice/" ++ code ++ "/paragraph/" ++ k, notice ("PDF" ++ page ++ "頁 " ++ code ++ "(" ++ k ++ ")"),
    fun f => f.item.rate.division != code || test f⟩

private def needsRecord (f : Facts) :=
  (f.item == .multifocal && !f.has .retinalSurgery) ||
  f.item == .macular || f.item == .fullField ||
  (f.item == .shape && f.has .transplant) ||
  (f.item == .childRefraction && (additions f != 0 || (f.has .suspected && f.has .correctedCharged))) ||
  (f.item.rate.division == "D263" && f.years < 6 && f.has .withRefraction && f.has .suspected)

def common : List Check := [
  ⟨"notice/ch2-part3/general/15", notice "PDF327頁 第3部通則15",
    fun f => !needsRecord f || f.periodRecord.any (·.correct)⟩,
  ⟨"notice/ch2-part3/general/12", notice "PDF327頁 第3部通則12", fun f => !f.has .derivedOnly⟩,
  ⟨"notice/ch2-part3/general/14", notice "PDF327頁 第3部通則14",
    fun f => !f.has .multipleMethods || f.has .mainMethod⟩,
  p "ch2-part3/general/5" "173" fun f => !f.has .splitSides,
  p "ch2-part3-section3-subsection7/general/1" "203" fun f => !f.has .contactPurpose || contact f,
  p "ch2-part3-section3-subsection7/general/2" "203" primaryWindow,
  ⟨"notice/ch2-part3-section3-subsection7/general/unnumbered", notice "PDF428頁 眼科学的検査共通事項",
    fun f => noticeWindow f && (!f.has .myopiaDrug || f.has .contactPurpose || f.has .startRecorded)⟩,
  ⟨"notice/D239-3/paragraph/3", notice "PDF424頁 D239-3(3)",
    fun f => f.item != .fundus || !f.has .neurologicalSeries⟩,
  ⟨"notice/D240/paragraph/1", notice "PDF425頁 D240(1)",
    fun f => f.item != .pressure || !f.has .tensilonSeries⟩]

def retina : List Check := [
  n "D255" "unnumbered" "428" fun f => f.has .ophthalmoscope,
  p "D255-2/note/unnumbered/1" "203" fun f => f.item != .vitreous || f.priorMonth == 0,
  p "D255-2/note/unnumbered/1" "203" fun f =>
    (f.item != .vitreous || !f.has .chargedFundusOrSlit) &&
    (!(slit f || f.item == .fundus) || !f.has .withVitreous),
  n "D255-2" "unnumbered" "428" fun f =>
    f.has .vitreousIndication && f.has .dilated && f.has .slitSpecialLensAndAllRegions,
  p "D256/note/1" "203" fun f => f.item != .digital || !f.has .digitalPrintCharged,
  n "D256" "1" "428" fun f => units f == 1,
  n "D256" "2" "428" fun f => !f.has .multipleCameraMethods || f.has .mainCamera,
  n "D256" "3" "428" fun f => f.item != .digital || f.has .digitalStorage,
  n "D256" "4" "428" fun f => f.item != .digital || filmTenths f == 0,
  n "D256" "5" "428" fun f => match f.film with
    | .regular x y => f.item == .digital || filmTenths f == x + y
    | _ => true,
  n "D256" "6" "428" fun f => match f.film with
    | .instant _ => filmTenths f <= 160
    | _ => true,
  n "D256" "7" "428–429" fun f => !f.has .convertedAnalog || f.item == .analog,
  n "D256" "8" "429" fun f => !f.has .wide || (f.years < 3 && f.has .infantRetinalSuspicion) ||
    (f.item == .fluorescence && f.has .vascularIndication),
  p "D256-2/note/unnumbered/1" "203" fun f => f.item != .retina3d || f.priorMonth == 0,
  p "D256-2/note/unnumbered/1" "203" fun f =>
    (f.item != .retina3d || !f.has .ordinaryCameraCharged) &&
    (!(camera f && f.item.rate.number == 1) || !f.has .withRetina3d),
  p "D256-3/note/unnumbered/1" "203" fun f => f.item != .angiography || f.priorMonth == 0,
  p "D256-3/note/unnumbered/1" "203" fun f =>
    (f.item != .angiography || !f.has .cameraCharged) && (!camera f || !f.has .withAngiography),
  n "D256-3" "unnumbered" "429" fun f => units f == 1,
  p "D257/note/unnumbered/1" "203" fun f =>
    f.item != .slitBoth || f.film == .unused || f.has .photoNecessary,
  n "D257" "1" "429" fun f => f.has .dilated && f.has .anteriorMediaRetina && !f.has .repeatedSlitCharge,
  n "D257" "2" "429" fun f => f.film == .unused || f.has .photoNecessary,
  ⟨"notice/D257/paragraph/3", notice "PDF429頁 D257(3)", fun f =>
    (f.item != .slitBoth || !f.has .stainRepeat) && (f.item != .slitFront || !f.has .afterBothSlit ||
      (f.has .stainRepeat && f.has .necessaryVitalStain && f.priorPhase == 0))⟩,
  n "D258" "unnumbered" "429" fun f => f.has .opaqueNoFundus || f.has .fundusDisease,
  n "D258-2" "unnumbered" "429" fun f => f.has .ergInsufficient &&
    (f.has .retinalSurgery || f.has .dystrophyDiagnosis || f.has .suspectedMacular),
  n "D258-2" "1" "429" fun f => !f.has .suspectedMacular ||
    (f.has .opaqueNoFundus && !f.has .recentThreeMonths),
  n "D258-2" "2" "429" fun f => !f.has .dystrophyDiagnosis || !f.has .recentThreeMonths,
  n "D258-2" "3" "429" fun f => !f.has .retinalSurgery || f.priorPhase == 0,
  p "D258-3/note/unnumbered/1" "203" fun f => f.item.rate.division != "D258-3" || valid f,
  n "D258-3" "unnumbered" "429" fun f => f.has .ergInsufficient,
  n "D258-3" "1" "429" fun f => f.item != .macular || f.priorYear == 0 || f.has .repeatReason,
  n "D258-3" "1" "429" fun f => f.item != .macular ||
    (f.has .ergInsufficient && f.has .dystrophyDiagnosis && f.has .layerAnalysis && f.priorYear == 0),
  n "D258-3" "2" "429" fun f => f.item != .fullField || (f.has .ergInsufficient &&
    (f.has .pigmentDifferentialAndFunction || f.has .dystrophyDiagnosis) &&
    (f.priorYear == 0 || f.has .repeatReason)),
  ⟨"notice/D258-3/paragraph/3", notice "PDF429頁 D258-3(3)", fun f =>
    ![Tariff.erg, .multifocal, .macular, .fullField].contains f.item ||
      !f.has .combinedAdvancedErg || f.has .mainErg⟩]

def vision : List Check := [
  n "D259" "1" "430" fun f => f.has .centralOrPeripheral,
  n "D259" "2" "430" fun f => !f.has .basicFieldOnly,
  n "D260" "unnumbered" "430" fun f => !f.has .extraRegionCharge,
  p "D261/item/1" "204" fun f => f.item != .childRefraction || f.years < 6,
  p "D261/item/2" "204" fun f => f.item != .refraction || f.years >= 6,
  p "D261/note/unnumbered/1" "204" fun f => f.item != .childRefraction ||
    !childEligible f || f.has .recentThreeMonths || !f.has .correctedCharged,
  n "D261" "1" "430" fun f => f.has .subjectiveOrObjective,
  n "D261" "2" "430" fun f => units f == (if f.has .drugBeforeAfter then 2 else 1),
  ⟨"notice/D261/paragraph/3", notice "PDF430頁 D261(3)", fun f =>
    (f.item.rate.division != "D261" || !f.has .correctedCharged || combinedVision f) &&
    (f.item.rate.division != "D263" || !f.has .withRefraction ||
      (combinedVision f && !(f.years < 6 && f.has .diagnosed && !f.has .glasses &&
        !f.has .recentThreeMonths)))⟩,
  n "D261" "4" "430" fun f => additions f == 0 || (childEligible f && !f.has .recentThreeMonths),
  n "D262" "1" "430" fun f => f.has .accommodationMeasured,
  n "D262" "2" "430" fun f => units f <= 2,
  p "D263/item/1" "204" fun f => f.item != .prescription || f.has .glasses,
  p "D263/item/2" "204" fun f => f.item != .corrected || !f.has .glasses,
  n "D263" "unnumbered" "430" fun f => !f.has .lensMeterCharged,
  p "D263-2/note/unnumbered/1" "204" fun f => f.item != .contrast || f.priorPhase == 0,
  n "D263-2" "unnumbered" "430" fun f => f.has .mtfCataractK282 && f.priorPhase == 0,
  n "D264" "1" "430" fun f => f.has .tonometry,
  n "D264" "2" "431" fun f => additions f <= loadPoints,
  p "D265-2/note/unnumbered/1" "204" fun f => f.item != .shape || f.priorMonth == 0,
  p "D265-2/note/unnumbered/1" "204" fun f =>
    (f.item != .shape || !f.has .curvatureCharged) && (f.item != .curvature || !f.has .shapeSameMonth),
  n "D265-2" "1" "431" fun f => f.has .deformed || f.has .transplant ||
    (f.has .cataractSurgery && f.astigmatismHundredths >= 200),
  n "D265-2" "2" "431" fun f => (!f.has .transplant || !f.has .withinTwoMonths) &&
    (!f.has .cataractSurgery || f.priorPhase == 0),
  n "D265-2" "3" "431" fun f => !f.has .deformed || !f.has .withLensPrescription,
  n "D266" "unnumbered" "431" fun f => f.has .adaptometer,
  n "D267" "unnumbered" "431" fun f => f.item != .color || !f.has .screeningOnly,
  n "D268" "unnumbered" "431" fun f => f.has .specifiedMotility,
  n "D269-2" "unnumbered" "431" fun f => f.has .noncontact,
  p "D270-2/note/unnumbered/1" "204" fun f => f.item != .lowVision ||
    (valid f && f.priorMonth == 0),
  n "D270-2" "1" "431" fun f => f.has .statutoryImpairment && f.has .residualVisionAidAndGuidance,
  n "D270-2" "2" "431" fun f => f.has .trainedDoctorExamAndJudgment && f.priorMonth == 0,
  n "D272" "unnumbered" "431" fun f => f.has .singleVision || f.has .stereoOrCorrespondence]

def anterior : List Check := [
  p "D273/note/unnumbered/1" "204" fun f => f.item != .slitFront || f.film == .unused || f.has .photoNecessary,
  ⟨"notice/D273/paragraph/1", notice "PDF431頁 D273(1)", fun f =>
    (f.item != .slitFront || f.has .anteriorMedia) && (!slit f || !f.has .withOtherSlit)⟩,
  n "D273" "2" "431" fun f => f.film == .unused || f.has .photoNecessary,
  n "D273" "3" "432" fun f => !f.has .stainRepeat || (f.has .necessaryVitalStain && f.priorPhase == 0),
  n "D274" "unnumbered" "432" fun f => f.has .gonioscopeIndication,
  p "D274-2/note/unnumbered/1" "204" fun f => f.item != .front3d || f.priorMonth == 0,
  p "D274-2/note/unnumbered/1" "204" fun f =>
    (f.item != .front3d || !f.has .shapeOrAngleCharged) &&
    (!(f.item == .shape || f.item == .angle) || !f.has .withFront3d),
  n "D274-2" "unnumbered" "432" fun f => f.has .frontIndication && f.priorMonth == 0,
  p "D275-2/note/unnumbered/1" "204" fun f => f.item != .leakage ||
    (f.has .afterFiltration && f.has .lessThanYear && f.has .strongLeakSuspicion),
  n "D275-2" "unnumbered" "432" fun f => f.has .experiencedDoctor,
  n "D277" "unnumbered" "432" fun f => f.has .schirmerOrEquivalent || f.has .irrigationOrDye,
  p "D277-2/note/unnumbered/1" "205" fun f => f.item != .duct || !f.has .sameDayK202,
  n "D278" "unnumbered" "432" fun f => !f.has .withEng || f.has .mainEog,
  n "D279" "unnumbered" "432" fun f => f.has .surgeryDecisionOrFollowup || f.has .keratoconusOrBullous,
  n "D280" "unnumbered" "432" fun f => f.has .inflammationLaserProteinAndCells,
  n "D281" "unnumbered" "432" fun f => f.has .pupilIndication,
  n "D282" "unnumbered" "432" fun f => f.has .opticNerveDiagnosis,
  n "D282-2" "1" "432" fun f => f.item != .preferential ||
    (behavioral f && f.has .plDevice && (!f.has .teller || f.has .bothBehavioral)),
  n "D282-2" "2" "432–433" fun f =>
    (f.item != .card || (behavioral f && f.has .teller)) && (!f.has .bothBehavioral || f.has .mainBehavioral)]

def lens : List Check := [
  p "D282-3/note/1" "205" fun f => !contact f || (f.has .contactPurpose &&
    (if f.item == .contact4 then f.registeredClass == some 0 &&
      f.registration.any (fun r => r.conforms && r.validOnServiceDate)
    else valid f && f.registeredClass == some f.item.rate.number)),
  p "D282-3/note/2" "205" fun f => !contact f || !f.has .nightFee,
  p "D282-3/note/3" "205" fun f =>
    !contact f || !f.has .priorContactVisit || f.has .revisitOrOutpatientOnly,
  n "D282-3" "1" "433" fun f => f.has .contactPurpose,
  n "D282-3" "2" "433" fun f => f.registration.any (·.conforms),
  n "D282-3" "3" "433" fun f => !f.has .nightFee,
  n "D282-3" "4" "433" fun f => !f.has .priorContactClaim || f.has .revisitOrOutpatientOnly,
  ⟨"notice/D282-3/paragraph/5", notice "PDF433頁 D282-3(5)", fun f => !f.has .contactPurpose ||
    ((contact f && !exception f && !f.has .separateEyeClaim) ||
    (!contact f && exception f && f.has .revisitOrOutpatientOnly))⟩]

/-- 転医の努力規定は点数の必要条件と分ける。 -/
def referral : Rule Facts (Option Bool) :=
  ⟨"notice/D282-3/paragraph/6", notice "PDF433頁 D282-3(6)", fun f needed =>
    needed = (if f.allVisits == 0 || f.contactVisits > f.allVisits then none else
      some ((f.item == .contact3 || f.item == .contact4) &&
        4 * f.contactVisits > 3 * f.allVisits && f.has .individualCareNeeded))⟩

def checks := common ++ retina ++ vision ++ anterior ++ lens
def eligibilityRules := checks.map Check.rule

def baseRule (t : Tariff) : Rule Facts Amount :=
  let r := t.rate
  let path := r.division ++ (if r.number == 0 then "/heading" else "/item/" ++ toString r.number)
  let page := if r.division < "D260" then "203" else if r.division < "D277" then "204" else "205"
  ⟨"primary/" ++ path, primary ("PDF" ++ page ++ "頁 " ++ path),
    fun f a => f.item = t → a.base = r.points * units f⟩

def wideRule : Rule Facts Amount :=
  ⟨"primary/D256/note/2", primary "PDF203頁 D256注2",
    fun f a => camera f → a.extra = additions f⟩

def childRule : Rule Facts Amount :=
  ⟨"primary/D261/note/unnumbered/1", primary "PDF204頁 D261注",
    fun f a => f.item = .childRefraction → a.extra = additions f⟩

def loadRule : Rule Facts Amount :=
  ⟨"primary/D264/note/unnumbered/1", primary "PDF204頁 D264注",
    fun f a => f.item = .pressure → a.extra = additions f⟩

def cameraFilm : Rule Facts Amount :=
  ⟨"primary/D256/note/1", primary "PDF203頁 D256注1",
    fun f a => camera f → a.film = filmTenths f⟩

def bothFilm : Rule Facts Amount :=
  ⟨"primary/D257/note/unnumbered/1", primary "PDF203頁 D257注",
    fun f a => f.item = .slitBoth → a.film = filmTenths f⟩

def frontFilm : Rule Facts Amount :=
  ⟨"primary/D273/note/unnumbered/1", primary "PDF204頁 D273注",
    fun f a => f.item = .slitFront → a.film = filmTenths f⟩

/-- 対象外の加算欄・フィルム欄は当該候補に計上しない。 -/
def fields : Rule Facts Amount :=
  ⟨"primary/ch2-part3/general/1", primary "PDF173頁 第3部通則1 各区分の内訳",
    fun f a =>
      (¬camera f → f.item ≠ .childRefraction → f.item ≠ .pressure → a.extra = additions f) ∧
      (¬camera f → f.item ≠ .slitBoth → f.item ≠ .slitFront → a.film = filmTenths f)⟩

-- ordinaryRate244To282 で同率を確認。フィルムは十分点、合計は百分点。
def total (f : Facts) (x : Nat) :=
  x * (10 + additionRate f.age 244 .ordinary)

def ageRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3/general/1", primary "PDF193頁 第3節通則1",
    fun f a => a.totalHundredths = total f ((a.base + a.extra) * 10 + a.film)⟩

def rules (t : Tariff) := baseRule t :: wideRule :: childRule :: loadRule :: cameraFilm ::
  bothFilm :: frontFilm :: fields :: ageRule :: eligibilityRules

def amount (f : Facts) : Amount :=
  let b := f.item.rate.points * units f
  ⟨b, additions f, filmTenths f, total f ((b + additions f) * 10 + filmTenths f)⟩

def evaluate (f : Facts) := if checks.all (·.test f) then some (amount f) else none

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
  simp only [rules, eligibilityRules, satisfies_cons, h]
  rcases a with ⟨b, x, y, z⟩
  simp only [baseRule, wideRule, childRule, loadRule, cameraFilm, bothFilm, frontFilm, fields, ageRule, evaluate, amount]
  by_cases hc : checks.all (·.test f) = true
  · simp only [hc, ite_true, Option.some.injEq, Amount.mk.injEq]
    constructor
    · rintro ⟨hb, hw, hc', hl, hd, hboth, hfront, ⟨hx, hy⟩, hz, _⟩
      have ex : x = additions f := by grind
      have ey : y = filmTenths f := by grind
      specialize hb trivial
      exact ⟨hb.symm, ex.symm, ey.symm, by rw [hb, ex, ey] at hz; exact hz.symm⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp
  · simp [hc]

theorem determines {f : Facts} {a : Amount} (h : evaluate f = some a) :
    DeterminesAt (rules f.item) f := by
  exact ⟨⟨a, (iff_evaluate f a).mpr h⟩, fun x y hx hy =>
    Option.some.inj (((iff_evaluate f x).mp hx).symm.trans ((iff_evaluate f y).mp hy))⟩

def resolve (input : Option Facts) : Option (Option Amount) := do
  let f ← input
  if (needsRecord f && f.periodRecord.isNone) ||
      f.visitKinds == 0 || f.simultaneousKinds == 0 || f.simultaneousKinds > f.visitKinds ||
      (f.item == .childRefraction && f.has .bothCorrected &&
        !(f.has .drugBeforeAfter && f.has .correctedPerformed)) ||
      ((contact f || f.item == .lowVision || f.item == .macular || f.item == .fullField) &&
      f.registration.isNone) || (contact f && f.registeredClass.isNone) ||
      (f.has .contactPurpose && exception f) || primaryWindow f != noticeWindow f ||
      (f.item == .macular && f.priorYear > 0 && f.has .repeatReason) ||
      PhysiologicalExaminations.ageGroup f.years (f.age == .newborn) != some f.age then none
  else some (evaluate f)

/-- 保留・候補不成立を除いた入口からも、存在と一意性を得る。 -/
theorem determinesResolved {f : Facts} {a : Amount} (h : resolve (some f) = some (some a)) :
    DeterminesAt (rules f.item) f := by
  apply determines (a := a)
  simp [resolve] at h
  grind

end Sanri.MedicalFee.Eye
