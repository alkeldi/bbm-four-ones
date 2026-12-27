import BBM.Cubes.SecondDigit.Certificate
import BBM.Cubes.SecondDigit.OrbitData

/-! The certificate for a normalized triple depends only on the products
of its residues with the inverse of the multiplier modulo nine. -/

namespace BBM.Cubes.SecondDigit

open Reciprocity.Eisenstein

private def c102 : Cert :=
  ⟨⟨-70, 0⟩, ⟨9, -128⟩, ⟨⟨-1049, 0⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-128, 423⟩, 2⟩, ⟨⟨70, 0⟩, 0⟩, ⟨⟨139456, -38016⟩, 1⟩, 4, 0, ⟨0, 1⟩⟩

private def c105 : Cert :=
  ⟨⟨2, -72⟩, ⟨-119, 0⟩, ⟨⟨1024, 999⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨103, 576⟩, 0⟩, ⟨⟨-2, 72⟩, 0⟩, ⟨⟨84160, -38016⟩, 0⟩, 4, 1, ⟨0, 1⟩⟩

private def c108 : Cert :=
  ⟨⟨74, 72⟩, ⟨137, 128⟩, ⟨⟨25, -999⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨25, 729⟩, 1⟩, ⟨⟨-74, -72⟩, 0⟩, ⟨⟨84160, -93312⟩, 2⟩, 4, 2, ⟨-1, -1⟩⟩

private def c132 : Cert :=
  ⟨⟨-6, -64⟩, ⟨1, -120⟩, ⟨⟨1033, 1041⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-632, -585⟩, 2⟩, ⟨⟨58, -6⟩, 1⟩, ⟨⟨88768, -51840⟩, 1⟩, 4, 0, ⟨0, 1⟩⟩

private def c135 : Cert :=
  ⟨⟨66, 56⟩, ⟨-127, 8⟩, ⟨⟨-17, -1032⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-401, -456⟩, 0⟩, ⟨⟨10, 66⟩, 1⟩, ⟨⟨82624, -100992⟩, 0⟩, 4, 1, ⟨0, 1⟩⟩

private def c138 : Cert :=
  ⟨⟨-54, 8⟩, ⟨129, 136⟩, ⟨⟨-1016, -9⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-503, -303⟩, 1⟩, ⟨⟨-62, -54⟩, 1⟩, ⟨⟨131776, -57984⟩, 2⟩, 4, 2, ⟨1, 0⟩⟩

private def c162 : Cert :=
  ⟨⟨58, 64⟩, ⟨-7, -136⟩, ⟨⟨-8, -1041⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨376, -81⟩, 2⟩, ⟨⟨64, 6⟩, 2⟩, ⟨⟨78016, -100992⟩, 1⟩, 4, 0, ⟨-1, -1⟩⟩

private def c165 : Cert :=
  ⟨⟨-62, -8⟩, ⟨-135, -8⟩, ⟨⟨-1007, 9⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨631, 72⟩, 0⟩, ⟨⟨-8, 54⟩, 2⟩, ⟨⟨121024, -51840⟩, 0⟩, 4, 1, ⟨-1, -1⟩⟩

private def c168 : Cert :=
  ⟨⟨10, -56⟩, ⟨121, 120⟩, ⟨⟨1015, 1032⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨529, 201⟩, 1⟩, ⟨⟨-56, -66⟩, 2⟩, ⟨⟨71872, -57984⟩, 2⟩, 4, 2, ⟨-1, -1⟩⟩

private def c402 : Cert :=
  ⟨⟨-74, -2⟩, ⟨0, -119⟩, ⟨⟨16, -1017⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨592, 135⟩, 0⟩, ⟨⟨-2, 72⟩, 2⟩, ⟨⟨84160, -38016⟩, 1⟩, 4, 0, ⟨-1, -1⟩⟩

private def c405 : Cert :=
  ⟨⟨-2, -74⟩, ⟨-128, 9⟩, ⟨⟨-1031, 9⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨439, -144⟩, 1⟩, ⟨⟨-74, -72⟩, 2⟩, ⟨⟨84160, -93312⟩, 0⟩, 4, 1, ⟨1, 0⟩⟩

private def c408 : Cert :=
  ⟨⟨70, 70⟩, ⟨128, 137⟩, ⟨⟨1015, 1008⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨697, 9⟩, 2⟩, ⟨⟨70, 0⟩, 2⟩, ⟨⟨139456, -38016⟩, 2⟩, 4, 2, ⟨-1, -1⟩⟩

private def c432 : Cert :=
  ⟨⟨-10, -66⟩, ⟨-8, -135⟩, ⟨⟨-1025, -24⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨88, 663⟩, 0⟩, ⟨⟨10, 66⟩, 0⟩, ⟨⟨82624, -100992⟩, 1⟩, 4, 0, ⟨1, 0⟩⟩

private def c435 : Cert :=
  ⟨⟨62, 54⟩, ⟨-136, -7⟩, ⟨⟨1048, 1047⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-65, 360⟩, 1⟩, ⟨⟨-62, -54⟩, 0⟩, ⟨⟨131776, -57984⟩, 0⟩, 4, 1, ⟨1, 0⟩⟩

private def c438 : Cert :=
  ⟨⟨-58, 6⟩, ⟨120, 121⟩, ⟨⟨-23, -1023⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨169, 513⟩, 2⟩, ⟨⟨58, -6⟩, 0⟩, ⟨⟨88768, -51840⟩, 2⟩, 4, 2, ⟨-1, -1⟩⟩

private def c462 : Cert :=
  ⟨⟨54, 62⟩, ⟨8, -127⟩, ⟨⟨1009, 1017⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-440, -369⟩, 0⟩, ⟨⟨-8, 54⟩, 1⟩, ⟨⟨121024, -51840⟩, 1⟩, 4, 0, ⟨-1, -1⟩⟩

private def c465 : Cert :=
  ⟨⟨-66, -10⟩, ⟨-120, 1⟩, ⟨⟨7, -1032⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-569, -648⟩, 1⟩, ⟨⟨-56, -66⟩, 1⟩, ⟨⟨71872, -57984⟩, 0⟩, 4, 1, ⟨0, 1⟩⟩

private def c468 : Cert :=
  ⟨⟨6, -58⟩, ⟨136, 129⟩, ⟨⟨-1016, 15⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-335, -519⟩, 2⟩, ⟨⟨64, 6⟩, 1⟩, ⟨⟨78016, -100992⟩, 2⟩, 4, 2, ⟨1, 0⟩⟩

private def c702 : Cert :=
  ⟨⟨-72, 2⟩, ⟨-9, -137⟩, ⟨⟨1033, 1017⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-464, -585⟩, 1⟩, ⟨⟨-74, -72⟩, 1⟩, ⟨⟨84160, -93312⟩, 1⟩, 4, 0, ⟨0, 1⟩⟩

private def c705 : Cert :=
  ⟨⟨0, -70⟩, ⟨-137, -9⟩, ⟨⟨7, -1008⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-569, -432⟩, 2⟩, ⟨⟨70, 0⟩, 1⟩, ⟨⟨139456, -38016⟩, 0⟩, 4, 1, ⟨1, 0⟩⟩

private def c708 : Cert :=
  ⟨⟨72, 74⟩, ⟨119, 119⟩, ⟨⟨-1040, -9⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-695, -711⟩, 0⟩, ⟨⟨-2, 72⟩, 1⟩, ⟨⟨84160, -38016⟩, 2⟩, 4, 2, ⟨1, 0⟩⟩

private def c732 : Cert :=
  ⟨⟨-8, -62⟩, ⟨7, -129⟩, ⟨⟨-8, -1017⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨568, -57⟩, 1⟩, ⟨⟨-62, -54⟩, 2⟩, ⟨⟨131776, -57984⟩, 1⟩, 4, 0, ⟨1, 0⟩⟩

private def c735 : Cert :=
  ⟨⟨64, 58⟩, ⟨-121, -1⟩, ⟨⟨-1031, -15⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨463, 72⟩, 2⟩, ⟨⟨58, -6⟩, 2⟩, ⟨⟨88768, -51840⟩, 0⟩, 4, 1, ⟨1, 0⟩⟩

private def c738 : Cert :=
  ⟨⟨-56, 10⟩, ⟨135, 127⟩, ⟨⟨1039, 1032⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨313, -207⟩, 0⟩, ⟨⟨10, 66⟩, 2⟩, ⟨⟨82624, -100992⟩, 2⟩, 4, 2, ⟨-1, -1⟩⟩

private def c762 : Cert :=
  ⟨⟨56, 66⟩, ⟨-1, -121⟩, ⟨⟨-1001, 24⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨40, 447⟩, 1⟩, ⟨⟨-56, -66⟩, 0⟩, ⟨⟨71872, -57984⟩, 1⟩, 4, 0, ⟨1, 0⟩⟩

private def c765 : Cert :=
  ⟨⟨-64, -6⟩, ⟨-129, 7⟩, ⟨⟨1000, 1023⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-41, 600⟩, 2⟩, ⟨⟨64, 6⟩, 0⟩, ⟨⟨78016, -100992⟩, 0⟩, 4, 1, ⟨0, 1⟩⟩

private def c768 : Cert :=
  ⟨⟨8, -54⟩, ⟨127, 135⟩, ⟨⟨1, -1047⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-191, 297⟩, 0⟩, ⟨⟨-8, 54⟩, 0⟩, ⟨⟨121024, -51840⟩, 2⟩, 4, 2, ⟨-1, -1⟩⟩

private def c201 : Cert :=
  ⟨⟨119, 0⟩, ⟨72, -2⟩, ⟨⟨265, 0⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 2⟩, ⟨⟨-119, 0⟩, 0⟩, ⟨⟨1909, 594⟩, 1⟩, 1, 0, ⟨1, 0⟩⟩

private def c204 : Cert :=
  ⟨⟨-137, -128⟩, ⟨0, 70⟩, ⟨⟨-128, 9⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨1096, 954⟩, 0⟩, ⟨⟨-128, 9⟩, 2⟩, ⟨⟨2773, 594⟩, 1⟩, 1, 0, ⟨0, 1⟩⟩

private def c207 : Cert :=
  ⟨⟨-9, 128⟩, ⟨-72, -74⟩, ⟨⟨-137, -9⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-1094, -144⟩, 1⟩, ⟨⟨-137, -9⟩, 1⟩, ⟨⟨2773, 1458⟩, 1⟩, 1, 0, ⟨0, 1⟩⟩

private def c231 : Cert :=
  ⟨⟨127, -8⟩, ⟨8, 62⟩, ⟨⟨-8, 249⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 2⟩, ⟨⟨-8, -135⟩, 2⟩, ⟨⟨2701, 810⟩, 1⟩, 1, 0, ⟨0, 1⟩⟩

private def c234 : Cert :=
  ⟨⟨-129, -136⟩, ⟨-64, -58⟩, ⟨⟨7, -129⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨1096, 1146⟩, 0⟩, ⟨⟨7, -129⟩, 1⟩, ⟨⟨2797, 1578⟩, 1⟩, 1, 0, ⟨0, 1⟩⟩

private def c237 : Cert :=
  ⟨⟨-1, 120⟩, ⟨56, -10⟩, ⟨⟨1, -120⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-902, 48⟩, 1⟩, ⟨⟨1, -120⟩, 0⟩, ⟨⟨2029, 906⟩, 1⟩, 1, 0, ⟨1, 0⟩⟩

private def c261 : Cert :=
  ⟨⟨135, 8⟩, ⟨-56, -66⟩, ⟨⟨-257, -249⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 2⟩, ⟨⟨127, 135⟩, 1⟩, ⟨⟨2869, 1578⟩, 1⟩, 1, 0, ⟨1, 0⟩⟩

private def c264 : Cert :=
  ⟨⟨-121, -120⟩, ⟨64, 6⟩, ⟨⟨121, 120⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨904, 954⟩, 0⟩, ⟨⟨121, 120⟩, 0⟩, ⟨⟨2197, 810⟩, 1⟩, 1, 0, ⟨-1, -1⟩⟩

private def c267 : Cert :=
  ⟨⟨7, 136⟩, ⟨-8, 54⟩, ⟨⟨136, 129⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-1094, 48⟩, 1⟩, ⟨⟨136, 129⟩, 2⟩, ⟨⟨2965, 906⟩, 1⟩, 1, 0, ⟨1, 0⟩⟩

private def c501 : Cert :=
  ⟨⟨128, -9⟩, ⟨70, 0⟩, ⟨⟨-128, 9⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-1094, 72⟩, 0⟩, ⟨⟨-128, 9⟩, 0⟩, ⟨⟨2773, 594⟩, 0⟩, 1, 1, ⟨1, 0⟩⟩

private def c504 : Cert :=
  ⟨⟨-128, -137⟩, ⟨-2, 72⟩, ⟨⟨247, -9⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 1⟩, ⟨⟨-137, -9⟩, 2⟩, ⟨⟨2773, 1458⟩, 0⟩, 1, 1, ⟨1, 0⟩⟩

private def c507 : Cert :=
  ⟨⟨0, 119⟩, ⟨-74, -72⟩, ⟨⟨-119, 0⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨880, 954⟩, 2⟩, ⟨⟨-119, 0⟩, 1⟩, ⟨⟨1909, 594⟩, 0⟩, 1, 1, ⟨-1, -1⟩⟩

private def c531 : Cert :=
  ⟨⟨136, 7⟩, ⟨6, 64⟩, ⟨⟨7, -129⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-1094, -120⟩, 0⟩, ⟨⟨7, -129⟩, 2⟩, ⟨⟨2797, 1578⟩, 0⟩, 1, 1, ⟨-1, -1⟩⟩

private def c534 : Cert :=
  ⟨⟨-120, -121⟩, ⟨-66, -56⟩, ⟨⟨1, 264⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 1⟩, ⟨⟨1, -120⟩, 1⟩, ⟨⟨2029, 906⟩, 0⟩, 1, 1, ⟨-1, -1⟩⟩

private def c537 : Cert :=
  ⟨⟨8, 135⟩, ⟨54, -8⟩, ⟨⟨-8, -135⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨1072, 954⟩, 2⟩, ⟨⟨-8, -135⟩, 0⟩, ⟨⟨2701, 810⟩, 0⟩, 1, 1, ⟨0, 1⟩⟩

private def c561 : Cert :=
  ⟨⟨120, -1⟩, ⟨-58, -64⟩, ⟨⟨121, 120⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-902, 72⟩, 0⟩, ⟨⟨121, 120⟩, 1⟩, ⟨⟨2197, 810⟩, 0⟩, 1, 1, ⟨0, 1⟩⟩

private def c564 : Cert :=
  ⟨⟨-136, -129⟩, ⟨62, 8⟩, ⟨⟨-248, -255⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 1⟩, ⟨⟨136, 129⟩, 0⟩, ⟨⟨2965, 906⟩, 0⟩, 1, 1, ⟨0, 1⟩⟩

private def c567 : Cert :=
  ⟨⟨-8, 127⟩, ⟨-10, 56⟩, ⟨⟨127, 135⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨1072, 1146⟩, 2⟩, ⟨⟨127, 135⟩, 2⟩, ⟨⟨2869, 1578⟩, 0⟩, 1, 1, ⟨1, 0⟩⟩

private def c801 : Cert :=
  ⟨⟨137, 9⟩, ⟨74, 2⟩, ⟨⟨-137, -9⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨1096, 1170⟩, 1⟩, ⟨⟨-137, -9⟩, 0⟩, ⟨⟨2773, 1458⟩, 2⟩, 1, 2, ⟨-1, -1⟩⟩

private def c804 : Cert :=
  ⟨⟨-119, -119⟩, ⟨2, 74⟩, ⟨⟨-119, 0⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-878, 72⟩, 2⟩, ⟨⟨-119, 0⟩, 2⟩, ⟨⟨1909, 594⟩, 2⟩, 1, 2, ⟨0, 1⟩⟩

private def c807 : Cert :=
  ⟨⟨9, 137⟩, ⟨-70, -70⟩, ⟨⟨256, 9⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 0⟩, ⟨⟨-128, 9⟩, 1⟩, ⟨⟨2773, 594⟩, 2⟩, 1, 2, ⟨-1, -1⟩⟩

private def c831 : Cert :=
  ⟨⟨121, 1⟩, ⟨10, 66⟩, ⟨⟨1, -120⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨904, 978⟩, 1⟩, ⟨⟨1, -120⟩, 2⟩, ⟨⟨2029, 906⟩, 2⟩, 1, 2, ⟨0, 1⟩⟩

private def c834 : Cert :=
  ⟨⟨-135, -127⟩, ⟨-62, -54⟩, ⟨⟨-8, -135⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-1070, 72⟩, 2⟩, ⟨⟨-8, -135⟩, 1⟩, ⟨⟨2701, 810⟩, 2⟩, 1, 2, ⟨0, 1⟩⟩

private def c837 : Cert :=
  ⟨⟨-7, 129⟩, ⟨58, -6⟩, ⟨⟨7, 255⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 0⟩, ⟨⟨7, -129⟩, 0⟩, ⟨⟨2797, 1578⟩, 2⟩, 1, 2, ⟨1, 0⟩⟩

private def c861 : Cert :=
  ⟨⟨129, -7⟩, ⟨-54, -62⟩, ⟨⟨136, 129⟩, 2⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨1096, 978⟩, 1⟩, ⟨⟨136, 129⟩, 1⟩, ⟨⟨2965, 906⟩, 2⟩, 1, 2, ⟨-1, -1⟩⟩

private def c864 : Cert :=
  ⟨⟨-127, -135⟩, ⟨66, 10⟩, ⟨⟨127, 135⟩, 1⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-1070, -120⟩, 2⟩, ⟨⟨127, 135⟩, 0⟩, ⟨⟨2869, 1578⟩, 2⟩, 1, 2, ⟨1, 0⟩⟩

private def c867 : Cert :=
  ⟨⟨1, 121⟩, ⟨-6, 58⟩, ⟨⟨-263, -264⟩, 0⟩, ⟨⟨1, 513⟩, 2⟩,
   ⟨⟨-2, -1026⟩, 0⟩, ⟨⟨121, 120⟩, 2⟩, ⟨⟨2197, 810⟩, 2⟩, 1, 2, ⟨1, 0⟩⟩

private def selectCert (x y z d : ℕ) : Cert :=
  let u := d^5%9
  match x*u%9, y*u%9, z*u%9 with
  | 1, 0, 2 => c102
  | 1, 0, 5 => c105
  | 1, 0, 8 => c108
  | 1, 3, 2 => c132
  | 1, 3, 5 => c135
  | 1, 3, 8 => c138
  | 1, 6, 2 => c162
  | 1, 6, 5 => c165
  | 1, 6, 8 => c168
  | 4, 0, 2 => c402
  | 4, 0, 5 => c405
  | 4, 0, 8 => c408
  | 4, 3, 2 => c432
  | 4, 3, 5 => c435
  | 4, 3, 8 => c438
  | 4, 6, 2 => c462
  | 4, 6, 5 => c465
  | 4, 6, 8 => c468
  | 7, 0, 2 => c702
  | 7, 0, 5 => c705
  | 7, 0, 8 => c708
  | 7, 3, 2 => c732
  | 7, 3, 5 => c735
  | 7, 3, 8 => c738
  | 7, 6, 2 => c762
  | 7, 6, 5 => c765
  | 7, 6, 8 => c768
  | 2, 0, 1 => c201
  | 2, 0, 4 => c204
  | 2, 0, 7 => c207
  | 2, 3, 1 => c231
  | 2, 3, 4 => c234
  | 2, 3, 7 => c237
  | 2, 6, 1 => c261
  | 2, 6, 4 => c264
  | 2, 6, 7 => c267
  | 5, 0, 1 => c501
  | 5, 0, 4 => c504
  | 5, 0, 7 => c507
  | 5, 3, 1 => c531
  | 5, 3, 4 => c534
  | 5, 3, 7 => c537
  | 5, 6, 1 => c561
  | 5, 6, 4 => c564
  | 5, 6, 7 => c567
  | 8, 0, 1 => c801
  | 8, 0, 4 => c804
  | 8, 0, 7 => c807
  | 8, 3, 1 => c831
  | 8, 3, 4 => c834
  | 8, 3, 7 => c837
  | 8, 6, 1 => c861
  | 8, 6, 4 => c864
  | 8, 6, 7 => c867
  | _, _, _ => c102

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem valid102 : ∀ t ∈ row102, (selectCert 1 0 2 t.d).fits 1 0 2 t = true := by
  decide +kernel

private theorem valid105 : ∀ t ∈ row105, (selectCert 1 0 5 t.d).fits 1 0 5 t = true := by
  decide +kernel

private theorem valid108 : ∀ t ∈ row108, (selectCert 1 0 8 t.d).fits 1 0 8 t = true := by
  decide +kernel

private theorem valid132 : ∀ t ∈ row132, (selectCert 1 3 2 t.d).fits 1 3 2 t = true := by
  decide +kernel

private theorem valid135 : ∀ t ∈ row135, (selectCert 1 3 5 t.d).fits 1 3 5 t = true := by
  decide +kernel

private theorem valid138 : ∀ t ∈ row138, (selectCert 1 3 8 t.d).fits 1 3 8 t = true := by
  decide +kernel

private theorem valid162 : ∀ t ∈ row162, (selectCert 1 6 2 t.d).fits 1 6 2 t = true := by
  decide +kernel

private theorem valid165 : ∀ t ∈ row165, (selectCert 1 6 5 t.d).fits 1 6 5 t = true := by
  decide +kernel

private theorem valid168 : ∀ t ∈ row168, (selectCert 1 6 8 t.d).fits 1 6 8 t = true := by
  decide +kernel

private theorem valid402 : ∀ t ∈ row402, (selectCert 4 0 2 t.d).fits 4 0 2 t = true := by
  decide +kernel

private theorem valid405 : ∀ t ∈ row405, (selectCert 4 0 5 t.d).fits 4 0 5 t = true := by
  decide +kernel

private theorem valid408 : ∀ t ∈ row408, (selectCert 4 0 8 t.d).fits 4 0 8 t = true := by
  decide +kernel

private theorem valid432 : ∀ t ∈ row432, (selectCert 4 3 2 t.d).fits 4 3 2 t = true := by
  decide +kernel

private theorem valid435 : ∀ t ∈ row435, (selectCert 4 3 5 t.d).fits 4 3 5 t = true := by
  decide +kernel

private theorem valid438 : ∀ t ∈ row438, (selectCert 4 3 8 t.d).fits 4 3 8 t = true := by
  decide +kernel

private theorem valid462 : ∀ t ∈ row462, (selectCert 4 6 2 t.d).fits 4 6 2 t = true := by
  decide +kernel

private theorem valid465 : ∀ t ∈ row465, (selectCert 4 6 5 t.d).fits 4 6 5 t = true := by
  decide +kernel

private theorem valid468 : ∀ t ∈ row468, (selectCert 4 6 8 t.d).fits 4 6 8 t = true := by
  decide +kernel

private theorem valid702 : ∀ t ∈ row702, (selectCert 7 0 2 t.d).fits 7 0 2 t = true := by
  decide +kernel

private theorem valid705 : ∀ t ∈ row705, (selectCert 7 0 5 t.d).fits 7 0 5 t = true := by
  decide +kernel

private theorem valid708 : ∀ t ∈ row708, (selectCert 7 0 8 t.d).fits 7 0 8 t = true := by
  decide +kernel

private theorem valid732 : ∀ t ∈ row732, (selectCert 7 3 2 t.d).fits 7 3 2 t = true := by
  decide +kernel

private theorem valid735 : ∀ t ∈ row735, (selectCert 7 3 5 t.d).fits 7 3 5 t = true := by
  decide +kernel

private theorem valid738 : ∀ t ∈ row738, (selectCert 7 3 8 t.d).fits 7 3 8 t = true := by
  decide +kernel

private theorem valid762 : ∀ t ∈ row762, (selectCert 7 6 2 t.d).fits 7 6 2 t = true := by
  decide +kernel

private theorem valid765 : ∀ t ∈ row765, (selectCert 7 6 5 t.d).fits 7 6 5 t = true := by
  decide +kernel

private theorem valid768 : ∀ t ∈ row768, (selectCert 7 6 8 t.d).fits 7 6 8 t = true := by
  decide +kernel

private theorem valid201 : ∀ t ∈ row201, (selectCert 2 0 1 t.d).fits 2 0 1 t = true := by
  decide +kernel

private theorem valid204 : ∀ t ∈ row204, (selectCert 2 0 4 t.d).fits 2 0 4 t = true := by
  decide +kernel

private theorem valid207 : ∀ t ∈ row207, (selectCert 2 0 7 t.d).fits 2 0 7 t = true := by
  decide +kernel

private theorem valid231 : ∀ t ∈ row231, (selectCert 2 3 1 t.d).fits 2 3 1 t = true := by
  decide +kernel

private theorem valid234 : ∀ t ∈ row234, (selectCert 2 3 4 t.d).fits 2 3 4 t = true := by
  decide +kernel

private theorem valid237 : ∀ t ∈ row237, (selectCert 2 3 7 t.d).fits 2 3 7 t = true := by
  decide +kernel

private theorem valid261 : ∀ t ∈ row261, (selectCert 2 6 1 t.d).fits 2 6 1 t = true := by
  decide +kernel

private theorem valid264 : ∀ t ∈ row264, (selectCert 2 6 4 t.d).fits 2 6 4 t = true := by
  decide +kernel

private theorem valid267 : ∀ t ∈ row267, (selectCert 2 6 7 t.d).fits 2 6 7 t = true := by
  decide +kernel

private theorem valid501 : ∀ t ∈ row501, (selectCert 5 0 1 t.d).fits 5 0 1 t = true := by
  decide +kernel

private theorem valid504 : ∀ t ∈ row504, (selectCert 5 0 4 t.d).fits 5 0 4 t = true := by
  decide +kernel

private theorem valid507 : ∀ t ∈ row507, (selectCert 5 0 7 t.d).fits 5 0 7 t = true := by
  decide +kernel

private theorem valid531 : ∀ t ∈ row531, (selectCert 5 3 1 t.d).fits 5 3 1 t = true := by
  decide +kernel

private theorem valid534 : ∀ t ∈ row534, (selectCert 5 3 4 t.d).fits 5 3 4 t = true := by
  decide +kernel

private theorem valid537 : ∀ t ∈ row537, (selectCert 5 3 7 t.d).fits 5 3 7 t = true := by
  decide +kernel

private theorem valid561 : ∀ t ∈ row561, (selectCert 5 6 1 t.d).fits 5 6 1 t = true := by
  decide +kernel

private theorem valid564 : ∀ t ∈ row564, (selectCert 5 6 4 t.d).fits 5 6 4 t = true := by
  decide +kernel

private theorem valid567 : ∀ t ∈ row567, (selectCert 5 6 7 t.d).fits 5 6 7 t = true := by
  decide +kernel

private theorem valid801 : ∀ t ∈ row801, (selectCert 8 0 1 t.d).fits 8 0 1 t = true := by
  decide +kernel

private theorem valid804 : ∀ t ∈ row804, (selectCert 8 0 4 t.d).fits 8 0 4 t = true := by
  decide +kernel

private theorem valid807 : ∀ t ∈ row807, (selectCert 8 0 7 t.d).fits 8 0 7 t = true := by
  decide +kernel

private theorem valid831 : ∀ t ∈ row831, (selectCert 8 3 1 t.d).fits 8 3 1 t = true := by
  decide +kernel

private theorem valid834 : ∀ t ∈ row834, (selectCert 8 3 4 t.d).fits 8 3 4 t = true := by
  decide +kernel

private theorem valid837 : ∀ t ∈ row837, (selectCert 8 3 7 t.d).fits 8 3 7 t = true := by
  decide +kernel

private theorem valid861 : ∀ t ∈ row861, (selectCert 8 6 1 t.d).fits 8 6 1 t = true := by
  decide +kernel

private theorem valid864 : ∀ t ∈ row864, (selectCert 8 6 4 t.d).fits 8 6 4 t = true := by
  decide +kernel

private theorem valid867 : ∀ t ∈ row867, (selectCert 8 6 7 t.d).fits 8 6 7 t = true := by
  decide +kernel

theorem certificates {x y z : ℕ} (hx : x < 9) (hy : y < 9) (hz : z < 9)
    (hd : (x%3 = 1 ∧ y%3 = 0 ∧ z%3 = 2) ∨ (x%3 = 2 ∧ y%3 = 0 ∧ z%3 = 1)) :
    ∀ t ∈ table x y z, ∃ s : Cert, s.fits x y z t := by
  intro t ht
  refine ⟨selectCert x y z t.d, ?_⟩
  rcases hd with hd|hd
  · have hx : x = 1 ∨ x = 4 ∨ x = 7 := by omega
    have hy : y = 0 ∨ y = 3 ∨ y = 6 := by omega
    have hz : z = 2 ∨ z = 5 ∨ z = 8 := by omega
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
    · exact valid102 t ht
    · exact valid105 t ht
    · exact valid108 t ht
    · exact valid132 t ht
    · exact valid135 t ht
    · exact valid138 t ht
    · exact valid162 t ht
    · exact valid165 t ht
    · exact valid168 t ht
    · exact valid402 t ht
    · exact valid405 t ht
    · exact valid408 t ht
    · exact valid432 t ht
    · exact valid435 t ht
    · exact valid438 t ht
    · exact valid462 t ht
    · exact valid465 t ht
    · exact valid468 t ht
    · exact valid702 t ht
    · exact valid705 t ht
    · exact valid708 t ht
    · exact valid732 t ht
    · exact valid735 t ht
    · exact valid738 t ht
    · exact valid762 t ht
    · exact valid765 t ht
    · exact valid768 t ht
  · have hx : x = 2 ∨ x = 5 ∨ x = 8 := by omega
    have hy : y = 0 ∨ y = 3 ∨ y = 6 := by omega
    have hz : z = 1 ∨ z = 4 ∨ z = 7 := by omega
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl
    · exact valid201 t ht
    · exact valid204 t ht
    · exact valid207 t ht
    · exact valid231 t ht
    · exact valid234 t ht
    · exact valid237 t ht
    · exact valid261 t ht
    · exact valid264 t ht
    · exact valid267 t ht
    · exact valid501 t ht
    · exact valid504 t ht
    · exact valid507 t ht
    · exact valid531 t ht
    · exact valid534 t ht
    · exact valid537 t ht
    · exact valid561 t ht
    · exact valid564 t ht
    · exact valid567 t ht
    · exact valid801 t ht
    · exact valid804 t ht
    · exact valid807 t ht
    · exact valid831 t ht
    · exact valid834 t ht
    · exact valid837 t ht
    · exact valid861 t ht
    · exact valid864 t ht
    · exact valid867 t ht

end BBM.Cubes.SecondDigit
