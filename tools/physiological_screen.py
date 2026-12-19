"""登録版の逆引き選別。端点検索で扱わないIDの個別レビュー結果。

見出しの判定を同区分の注・通知へ継承しない。未登録IDは未選別に残す。
空のIDは台帳の出典条項に数えない。
"""

SCREEN = {"": "出典条項以外"}


# 適応・手続・単価等（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
clarification/r08-08/question/11 clarification/r08-20260401-02-medical/question/107
notice/D200/paragraph/5 notice/D206/paragraph/7 notice/D206/paragraph/8 notice/D206/paragraph/9
notice/D207/paragraph/3 notice/D208/paragraph/1 notice/D208/paragraph/2 notice/D208/paragraph/3
notice/D208/paragraph/5+notice/D208/paragraph/5/a notice/D209/paragraph/2 notice/D209/paragraph/3
notice/D210-3/paragraph/1 notice/D210-3/paragraph/3 notice/D210-4/paragraph/1 notice/D210/paragraph/2
notice/D211-2/paragraph/1 notice/D211-3/paragraph/2
notice/D211-3/paragraph/3+notice/D211-3/paragraph/3/a
notice/D211-3/paragraph/3+notice/D211-3/paragraph/3/i notice/D211-3/paragraph/4
notice/D211-4/paragraph/2 notice/D211-4/paragraph/3+notice/D211-4/paragraph/3/a
notice/D211-4/paragraph/3+notice/D211-4/paragraph/3/i
notice/D211-4/paragraph/4+notice/D211-4/paragraph/4/a
notice/D211-4/paragraph/4+notice/D211-4/paragraph/4/i notice/D211/paragraph/2 notice/D212/paragraph/1
notice/D214/paragraph/1 notice/D214/paragraph/1/a notice/D214/paragraph/1/e notice/D214/paragraph/1/i
notice/D214/paragraph/1/ka notice/D214/paragraph/1/o notice/D214/paragraph/1/u notice/D214/paragraph/5
notice/D215-4/paragraph/2 notice/D215/paragraph/1 notice/D215/paragraph/16 notice/D215/paragraph/17
notice/D215/paragraph/18 notice/D215/paragraph/19+notice/D215/paragraph/19/u notice/D215/paragraph/3
notice/D215/paragraph/4 notice/D215/paragraph/6 notice/D215/paragraph/8 notice/D215/paragraph/9
notice/D216-2/paragraph/1 notice/D216-3/paragraph/unnumbered notice/D217/paragraph/2
notice/D217/paragraph/3 notice/D217/paragraph/4 notice/D217/paragraph/5 notice/D219/paragraph/1
notice/D220/paragraph/1 notice/D220/paragraph/2 notice/D220/paragraph/5 notice/D222/paragraph/2
notice/D224/paragraph/1 notice/D225-4/paragraph/1 notice/D225-4/paragraph/2 notice/D225-4/paragraph/5
notice/D225/paragraph/1 notice/D228/paragraph/unnumbered notice/D230/paragraph/1 notice/D230/paragraph/4
notice/D231-2/paragraph/1 notice/D231-2/paragraph/2 notice/D231/paragraph/1 notice/D231/paragraph/2
notice/D233/paragraph/1 notice/D233/paragraph/2 notice/D233/paragraph/3 notice/D234/paragraph/1
notice/D234/paragraph/4 notice/D235/paragraph/1 notice/D235/paragraph/3 notice/D236-2/paragraph/3
notice/D237-2/paragraph/2 notice/D237-3/paragraph/2 notice/D238/paragraph/3 notice/D239-3/paragraph/2
notice/D239-4/paragraph/2 notice/D239-5/paragraph/unnumbered notice/D242/paragraph/unnumbered
notice/D244-2/paragraph/1 notice/D244-2/paragraph/2 notice/D244/paragraph/1 notice/D244/paragraph/2
notice/D244/paragraph/3 notice/D244/paragraph/4 notice/D244/paragraph/8 notice/D244/paragraph/9
notice/D245/paragraph/unnumbered notice/D248/paragraph/unnumbered notice/D250/paragraph/3
notice/D250/paragraph/8 notice/D250/paragraph/9 notice/D251/paragraph/1 notice/D252/paragraph/unnumbered
notice/D253/paragraph/1 notice/D254/paragraph/2 notice/D255-2/paragraph/unnumbered
notice/D255/paragraph/unnumbered notice/D256/paragraph/3 notice/D256/paragraph/5 notice/D256/paragraph/6
notice/D256/paragraph/8 notice/D257/paragraph/2 notice/D258-2/paragraph/unnumbered
notice/D258-3/paragraph/unnumbered notice/D261/paragraph/1 notice/D262/paragraph/2
notice/D265-2/paragraph/1 notice/D265-2/paragraph/3 notice/D266/paragraph/unnumbered
notice/D267/paragraph/unnumbered notice/D268/paragraph/unnumbered notice/D269-2/paragraph/unnumbered
notice/D270-2/paragraph/1 notice/D272/paragraph/unnumbered notice/D273/paragraph/2
notice/D274/paragraph/unnumbered notice/D275-2/paragraph/unnumbered notice/D277/paragraph/unnumbered
notice/D279/paragraph/unnumbered notice/D280/paragraph/unnumbered notice/D281/paragraph/unnumbered
notice/D282-2/paragraph/1 notice/D282-3/paragraph/6 notice/D282/paragraph/unnumbered
notice/D285/paragraph/1 notice/D285/paragraph/10 notice/D285/paragraph/12 notice/D285/paragraph/13
notice/D285/paragraph/15 notice/D285/paragraph/2 notice/D285/paragraph/3 notice/D285/paragraph/4
notice/D285/paragraph/5 notice/D285/paragraph/6 notice/D285/paragraph/7 notice/D285/paragraph/8
notice/D285/paragraph/9 notice/D286/paragraph/1 notice/D286/paragraph/2 notice/D286/paragraph/3
notice/D286/paragraph/4 notice/D287/paragraph/10 notice/D287/paragraph/3 notice/D287/paragraph/4
notice/D287/paragraph/5 notice/D287/paragraph/6 notice/D287/paragraph/7 notice/D287/paragraph/8
notice/D287/paragraph/9 notice/D288/paragraph/2 notice/D288/paragraph/3 notice/D288/paragraph/4
notice/D288/paragraph/5 notice/D289/paragraph/2 notice/D289/paragraph/4 notice/D291-2/paragraph/2
notice/D291-2/paragraph/4 notice/D291-2/paragraph/5 notice/D291-3/paragraph/2 notice/D291/paragraph/3
notice/D296-3/paragraph/1 notice/D296-3/paragraph/2 notice/D296-3/paragraph/3 notice/D298-2/paragraph/1
notice/D302-2/paragraph/1 notice/D302-2/paragraph/2 notice/D302/paragraph/unnumbered
notice/D304/paragraph/unnumbered notice/D306/paragraph/1 notice/D306/paragraph/3 notice/D306/paragraph/4
notice/D308/paragraph/unnumbered notice/D309/paragraph/unnumbered notice/D310/paragraph/1
notice/D310/paragraph/2 notice/D310/paragraph/4 notice/D311/paragraph/2 notice/D311/paragraph/3
notice/D312-2/paragraph/unnumbered notice/D312/paragraph/unnumbered notice/D313/paragraph/1
notice/D313/paragraph/4 notice/D313/paragraph/5 notice/D313/paragraph/6 notice/D317-2/paragraph/1
notice/D317-2/paragraph/2 notice/D317-2/paragraph/3 notice/D317-2/paragraph/5 notice/D317/paragraph/1
notice/D317/paragraph/2 notice/D317/paragraph/3 notice/D317/paragraph/5
notice/ch2-part3-section3-subsection1/general/1 notice/ch2-part3-section3-subsection1/general/2/1/a
notice/ch2-part3-section3-subsection1/general/2/2/b notice/ch2-part3-section3-subsection1/general/2/2/d
notice/ch2-part3-section3-subsection1/general/2/2/e notice/ch2-part3-section3-subsection12/general/1
notice/ch2-part3-section3-subsection12/general/14 notice/ch2-part3-section3-subsection12/general/15
notice/ch2-part3-section3-subsection12/general/2 notice/ch2-part3-section3-subsection12/general/3
notice/ch2-part3-section3-subsection12/general/4 notice/ch2-part3-section3-subsection12/general/6
notice/ch2-part3-section3-subsection12/general/7 notice/ch2-part3-section3-subsection12/general/8
notice/ch2-part3-section3/general/2 notice/ch2-part3-section3/general/3
notice/ch2-part3-section3/general/4 notice/ch2-part3/general/15 primary/D201/item/2 primary/D206/note/1
primary/D206/note/10 primary/D206/note/2 primary/D206/note/3 primary/D206/note/4 primary/D206/note/5
primary/D206/note/6 primary/D206/note/9 primary/D208/item/1 primary/D208/item/4
primary/D208/note/unnumbered/1 primary/D209/item/1 primary/D209/note/1 primary/D210-3/note/1
primary/D210-3/note/2 primary/D210/note/2 primary/D211-2/note/unnumbered/1 primary/D211-3/note/1
primary/D211-4/note/1 primary/D211/note/3 primary/D214-2/heading primary/D214/note/3 primary/D215/item/2
primary/D215/item/3/note/2 primary/D215/note/2 primary/D215/note/7 primary/D217/item/1/note
primary/D217/item/2/note primary/D220/item/1 primary/D220/note/1 primary/D222/item/1
primary/D225-4/note/unnumbered/1 primary/D227/item/1 primary/D230/item/1 primary/D231-2/note/1
primary/D231/note/unnumbered/1 primary/D234/heading primary/D235-2/note/unnumbered/1
primary/D235-3/item/1 primary/D235-3/item/2 primary/D235-3/note/unnumbered/1 primary/D235/note/2
primary/D236-2/note/1 primary/D236-2/note/2 primary/D236-3/note/1 primary/D236-3/note/2
primary/D237/note/1 primary/D237/note/2 primary/D238/note/2 primary/D238/note/3
primary/D239-3/note/unnumbered/1 primary/D239/note/2 primary/D239/note/3 primary/D244-2/item/2
primary/D256/note/1 primary/D256/note/2 primary/D257/note/unnumbered/1 primary/D258-3/note/unnumbered/1
primary/D261/note/unnumbered/1 primary/D264/note/unnumbered/1 primary/D273/note/unnumbered/1
primary/D275-2/note/unnumbered/1 primary/D282-3/note/1 primary/D286/note/1 primary/D287/note/1
primary/D289/item/2 primary/D296-3/note/unnumbered/1 primary/D302/note/unnumbered/1 primary/D306/note/1
primary/D306/note/2 primary/D308/note/2 primary/D308/note/3 primary/D308/note/4 primary/D310/note/2
primary/D310/note/3 primary/D312-2/heading primary/D312/note/unnumbered/1 primary/D313/note/1
primary/D313/note/2 primary/D313/note/3 primary/D313/note/4 primary/D317-2/note/unnumbered/1
primary/D317/note/unnumbered/1 primary/D325/note/1 primary/D325/note/3
primary/ch2-part3-section3-subsection1/general/1 primary/ch2-part3-section3-subsection1/general/2
primary/ch2-part3-section3-subsection11/general/unnumbered
primary/ch2-part3-section3-subsection12/general/1 primary/ch2-part3-section3-subsection12/general/2
primary/ch2-part3-section3-subsection12/general/3 primary/ch2-part3-section3-subsection12/general/4
primary/ch2-part3-section3-subsection12/general/5
primary/ch2-part3-section3-subsection2/general/unnumbered
primary/ch2-part3-section3-subsection4/general/unnumbered
primary/ch2-part3-section3-subsection5/general/1 primary/ch2-part3-section3-subsection5/general/2
primary/ch2-part3-section3/general/1 primary/ch2-part3-section3/general/2 primary/ch2-part3/general/1
""".split(), "適応・手続・単価等"))

# 出典条項以外（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
composition/D206 composition/cardiorespiratory composition/monitoring
""".split(), "出典条項以外"))

# 構成費用・対象コード未確定（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
notice/D200/paragraph/1 notice/D200/paragraph/3 notice/D201/paragraph/unnumbered
notice/D204/paragraph/unnumbered notice/D210-3/paragraph/2 notice/D210/paragraph/1
notice/D215/paragraph/19+notice/D215/paragraph/19/a notice/D215/paragraph/5
notice/D218/paragraph/unnumbered notice/D220/paragraph/3 notice/D225-4/paragraph/3
notice/D227/paragraph/unnumbered notice/D234/paragraph/2 notice/D246/paragraph/unnumbered
notice/D253/paragraph/2 notice/D259/paragraph/2 notice/D263/paragraph/unnumbered
notice/D285/paragraph/14 notice/D289/paragraph/3 notice/D291-2/paragraph/3 notice/D306/paragraph/2
notice/D317-2/paragraph/4 notice/D317/paragraph/4 notice/D319/paragraph/unnumbered
notice/ch2-part3-section3-subsection1/general/2/2/a notice/ch2-part3-section3-subsection1/general/3
notice/ch2-part3/general/12 notice/ch2-part3/general/3 primary/D200/item/1 primary/D200/item/2
primary/D210-3/note/3 primary/D210/note/1 primary/D214/note/2 primary/D215/heading primary/D216/heading
primary/D220/note/2 primary/D225/heading primary/D235/heading primary/D240/item/1
""".split(), "構成費用・対象コード未確定"))

# 他部・他節等の関連行為（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
notice/D206/paragraph/1 notice/D206/paragraph/2 notice/D206/paragraph/3 notice/D206/paragraph/4
notice/D215/paragraph/20 notice/D217/paragraph/6 notice/D220/paragraph/8 notice/D223-2/paragraph/2
notice/D223/paragraph/1 notice/D223/paragraph/2 notice/D224/paragraph/2 notice/D225/paragraph/2
notice/D226/paragraph/1 notice/D226/paragraph/2 notice/D230/paragraph/5 notice/D231-2/paragraph/6
notice/D231/paragraph/5 notice/D250/paragraph/5 notice/D256/paragraph/4 notice/D282-3/paragraph/3
notice/D282-3/paragraph/4 notice/D287/paragraph/2 notice/D291/paragraph/5 notice/D296-3/paragraph/6
notice/D314/paragraph/1 notice/D320/paragraph/unnumbered notice/D325/paragraph/1 notice/D325/paragraph/2
notice/ch2-part3-section3-subsection12/general/10 notice/ch2-part3-section3-subsection12/general/11
notice/ch2-part3-section3-subsection12/general/12 notice/ch2-part3-section3-subsection12/general/13
notice/ch2-part3-section3-subsection12/general/9 primary/D215/note/1 primary/D220/note/3
primary/D220/note/4 primary/D223/note/unnumbered/1 primary/D225-2/note/unnumbered/1
primary/D277-2/note/unnumbered/1 primary/D282-3/note/2 primary/D282-3/note/3 primary/D291-2/note/2
primary/D308/note/1
""".split(), "他部・他節等の関連行為"))

# 加算・再検査のコード対応保留（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
notice/D313/paragraph/7
""".split(), "加算・再検査のコード対応保留"))

# 入院限定（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
notice/D291-3/paragraph/1 primary/D291-3/note/unnumbered/1
""".split(), "入院限定"))

# 方法・部位と端点の対応保留（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
notice/ch2-part3/general/14 primary/ch2-part3/general/5
""".split(), "方法・部位と端点の対応保留"))

# 単価・見出し（区分ごとの条項ID）
SCREEN.update(dict.fromkeys("""
primary/D200/item/3 primary/D200/item/4 primary/D200/item/5 primary/D201/item/1 primary/D202/item/1
primary/D202/item/2 primary/D203/item/1 primary/D203/item/2 primary/D204/heading primary/D205/heading
primary/D206/item/1 primary/D206/item/2 primary/D207/item/1 primary/D207/item/2 primary/D207/item/3
primary/D207/item/5 primary/D208/item/2 primary/D208/item/3 primary/D208/item/5 primary/D209/item/2
primary/D210-2/heading primary/D210-3/heading primary/D210-4/heading primary/D210/item/1
primary/D210/item/2 primary/D211-2/heading primary/D211-3/heading primary/D211-4/heading
primary/D211/heading primary/D212-2/heading primary/D212/heading primary/D213/heading
primary/D214/item/1 primary/D214/item/2 primary/D214/item/3 primary/D214/item/4 primary/D214/item/5
primary/D214/item/6 primary/D215-2/heading primary/D215-3/heading primary/D215-4/heading
primary/D215/item/1 primary/D215/item/3 primary/D215/item/5 primary/D216-2/item/1 primary/D216-2/item/2
primary/D216-3/heading primary/D217/item/1 primary/D217/item/2 primary/D217/item/3 primary/D217/item/4
primary/D218/item/1 primary/D218/item/2 primary/D218/item/3 primary/D221-2/heading
primary/D225-3/heading primary/D225-4/heading primary/D225/item/1 primary/D232/heading
primary/D233/item/1 primary/D233/item/2 primary/D236-2/item/1 primary/D236-2/item/2
primary/D236-3/item/1 primary/D236-3/item/2 primary/D236/item/1 primary/D236/item/2 primary/D236/item/3
primary/D236/item/4 primary/D237-2/heading primary/D237-3/heading primary/D237/item/1
primary/D237/item/2 primary/D237/item/3 primary/D238/item/1 primary/D238/item/2 primary/D239-3/heading
primary/D239-4/heading primary/D239-5/heading primary/D240/item/2 primary/D241/item/1
primary/D241/item/2 primary/D242/item/1 primary/D242/item/2 primary/D242/item/3 primary/D242/item/4
primary/D244/item/1 primary/D244/item/2 primary/D245/heading primary/D246/heading primary/D247/item/1
primary/D247/item/2 primary/D247/item/3 primary/D247/item/4 primary/D247/item/5 primary/D248/heading
primary/D249/heading primary/D250/item/3 primary/D250/item/5 primary/D250/item/6 primary/D251/item/1
primary/D251/item/2 primary/D251/item/3 primary/D252/heading primary/D253/item/1 primary/D253/item/2
primary/D255-2/heading primary/D255/heading primary/D256-2/heading primary/D256-3/heading
primary/D256/item/1 primary/D256/item/2 primary/D256/item/3 primary/D257/heading primary/D258-2/heading
primary/D258-3/heading primary/D258/heading primary/D259/heading primary/D260/item/1 primary/D260/item/2
primary/D261/item/1 primary/D261/item/2 primary/D262/heading primary/D263-2/heading primary/D263/item/1
primary/D263/item/2 primary/D264/heading primary/D265-2/heading primary/D265/heading
primary/D266/heading primary/D267/item/1 primary/D267/item/2 primary/D268/heading primary/D269-2/heading
primary/D269/heading primary/D270-2/heading primary/D271/heading primary/D272/heading
primary/D273/heading primary/D274-2/heading primary/D274/heading primary/D275-2/heading
primary/D275/heading primary/D277-2/heading primary/D277/heading primary/D278/heading
primary/D279/heading primary/D280/heading primary/D281/heading primary/D282-2/item/1
primary/D282-2/item/2 primary/D282-3/item/1 primary/D282-3/item/2 primary/D282-3/item/3
primary/D282-3/item/4 primary/D282-4/heading primary/D282/heading primary/D283/item/1
primary/D283/item/2 primary/D283/item/3 primary/D284/item/1 primary/D284/item/2 primary/D284/item/3
primary/D285/item/1 primary/D285/item/2 primary/D285/item/3 primary/D286-2/heading primary/D286/heading
primary/D288/item/2 primary/D289/item/1 primary/D289/item/3 primary/D289/item/4 primary/D290-2/heading
primary/D290/heading primary/D291-2/heading primary/D291-3/heading primary/D292/item/1
primary/D292/item/2 primary/D292/item/3 primary/D292/item/4 primary/D293/heading primary/D293/item/2
primary/D294/heading primary/D295/heading primary/D296-2/heading primary/D296-3/heading
primary/D296/heading primary/D298-2/heading primary/D299/heading primary/D300-2/heading
primary/D300/heading primary/D302-2/heading primary/D302/heading primary/D303/heading
primary/D304/heading primary/D306/heading primary/D308/heading primary/D309/heading
primary/D310-2/heading primary/D310/item/1 primary/D310/item/2 primary/D310/item/3 primary/D310/item/4
primary/D311-2/heading primary/D311/heading primary/D312/heading primary/D313/item/1 primary/D313/item/2
primary/D314/heading primary/D315/heading primary/D316/heading primary/D317-2/heading
primary/D317/heading primary/D318/heading primary/D319/heading primary/D320/heading primary/D321/heading
primary/D322/heading primary/D323/heading primary/D324/heading primary/D325/heading
""".split(), "単価・見出し"))
