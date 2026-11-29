import Sanri.SpecimenSelectionInventory

namespace Sanri.MedicalFee.SpecimenSelectionInventory

inductive LegacyGap where
  | bundle | frequency | unidentified
  deriving DecidableEq

inductive LegacyTarget where
  | registered (first : String) (additional : List String := [])
  | unregistered (reason : LegacyGap)
  deriving DecidableEq

def LegacyTarget.ids : LegacyTarget → List String
  | .registered first additional => first :: additional
  | .unregistered _ => []

structure LegacyConnection where
  /-- 旧表で一種として数えた条項と相手側の参照。 -/
  references : List String
  target : LegacyTarget

private def legacy (id : String) (related : List String := []) : LegacyConnection :=
  ⟨id :: related, .registered id⟩

/-- 旧接続表の順に、11種、16種、44種、15種、3種。
後段に再掲された D001(3) と D010 側の再掲は一度だけ数える。 -/
def legacyConnections : List LegacyConnection := [
  legacy "notice/D001/paragraph/3",
  legacy "notice/D001/paragraph/4/i",
  legacy "notice/D001/paragraph/6/i",
  legacy "notice/D001/paragraph/9/i",
  legacy "notice/D002/paragraph/5" ["notice/D002-2/paragraph/2"],
  legacy "notice/D005/paragraph/3",
  legacy "notice/D005/paragraph/7",
  legacy "notice/D006/paragraph/8/i",
  legacy "primary/D006-4/note/2",
  legacy "primary/D017/note/unnumbered/1" ["primary/D002/note/1", "primary/D002-2/note/1"],
  legacy "notice/D018/paragraph/1/u",
  legacy "notice/D003/paragraph/4/u",
  legacy "notice/D004/paragraph/1",
  legacy "notice/D004/paragraph/13/i",
  legacy "notice/D004-2/paragraph/7" ["notice/D006-2/paragraph/2", "notice/D006-6/paragraph/2", "notice/D006-14/paragraph/2", "notice/D006-16/paragraph/2"],
  legacy "notice/D004-2/paragraph/8" ["notice/D006-12/paragraph/4"],
  legacy "notice/D004-2/paragraph/9",
  legacy "notice/D004-2/paragraph/10",
  legacy "notice/D004-2/paragraph/11",
  legacy "notice/D006-15/paragraph/3",
  legacy "notice/D005/paragraph/9" ["notice/D007/paragraph/14"],
  legacy "notice/D007/paragraph/2",
  legacy "notice/D007/paragraph/3",
  legacy "notice/D007/paragraph/5",
  legacy "notice/D007/paragraph/7",
  legacy "notice/D007/paragraph/9",
  legacy "notice/D007/paragraph/12",
  legacy "notice/D007/paragraph/15",
  legacy "notice/D007/paragraph/17/e",
  legacy "notice/D007/paragraph/18",
  legacy "notice/D007/paragraph/23/i" ["notice/D007/paragraph/25"],
  legacy "notice/D007/paragraph/26",
  legacy "notice/D007/paragraph/21",
  legacy "notice/D007/paragraph/22",
  legacy "notice/D007/paragraph/38",
  legacy "notice/D007/paragraph/27",
  legacy "notice/D007/paragraph/30",
  legacy "notice/D007/paragraph/40/i",
  legacy "notice/D007/paragraph/41/i",
  legacy "notice/D007/paragraph/42/i",
  legacy "notice/D007/paragraph/43/u",
  legacy "notice/D008/paragraph/3",
  legacy "notice/D008/paragraph/6/i",
  legacy "notice/D008/paragraph/7/i" ["notice/D008/paragraph/10/i", "notice/D008/paragraph/24"],
  legacy "notice/D008/paragraph/13",
  legacy "notice/D008/paragraph/15",
  legacy "notice/D008/paragraph/16",
  legacy "notice/D008/paragraph/18",
  legacy "notice/D008/paragraph/25",
  legacy "notice/D008/paragraph/26/i",
  legacy "notice/D008/paragraph/4",
  legacy "notice/D008/paragraph/19",
  legacy "notice/D009/paragraph/3",
  legacy "notice/D009/paragraph/5",
  legacy "notice/D009/paragraph/8",
  legacy "notice/D009/paragraph/10/i",
  legacy "notice/D009/paragraph/15",
  legacy "notice/D009/paragraph/20/u",
  legacy "notice/D009/paragraph/21/u",
  legacy "notice/D009/paragraph/21/e",
  legacy "notice/D009/paragraph/24/i",
  legacy "notice/D011/paragraph/4/u",
  legacy "notice/D012/paragraph/2" ["notice/D012/paragraph/18", "notice/D012/paragraph/29"],
  legacy "notice/D012/paragraph/4",
  legacy "notice/D012/paragraph/23",
  legacy "notice/D012/paragraph/28",
  legacy "notice/D012/paragraph/31/i",
  legacy "notice/D012/paragraph/38/i",
  legacy "notice/D012/paragraph/43/i",
  legacy "notice/D012/paragraph/48/e",
  legacy "notice/D012/paragraph/56",
  legacy "notice/D013/paragraph/5",
  legacy "notice/D013/paragraph/6",
  legacy "notice/D013/paragraph/8" ["notice/D023/paragraph/4"],
  legacy "notice/D014/paragraph/8",
  legacy "notice/D014/paragraph/12",
  legacy "notice/D015/paragraph/4/i" ["notice/D015/paragraph/4/a"],
  legacy "notice/D015/paragraph/11/i",
  legacy "notice/D018/paragraph/1/e",
  legacy "notice/D023/paragraph/36/i",
  legacy "notice/D023/paragraph/37/u",
  legacy "notice/D023/paragraph/37/e",
  legacy "notice/D023/paragraph/39/i",
  legacy "notice/D023/paragraph/16/u",
  legacy "notice/D023-2/paragraph/1/i",
  legacy "notice/D023-2/paragraph/4/i",
  legacy "notice/D006-22/paragraph/3",
  legacy "notice/D006-24/paragraph/2",
  legacy "notice/ch2-part3-section4/general/3"]

example : legacyConnections.length = 89 ∧
    (legacyConnections.map (·.references)).Nodup := by decide

set_option maxRecDepth 2048 in
example : inventory.length = 131 ∧ legacyConnections.all (fun row =>
    decide row.target.ids.Nodup && row.target.ids.all (fun id => (inventory.map Entry.id).contains id)) = true := by decide

example : (legacyConnections.filter (·.target.ids.isEmpty)).length = 0 ∧
    (legacyConnections.filter (fun row => row.target.ids.length > 1)).length = 0 ∧
    (legacyConnections.flatMap (·.target.ids)).eraseDups.length = 89 := by decide

end Sanri.MedicalFee.SpecimenSelectionInventory
