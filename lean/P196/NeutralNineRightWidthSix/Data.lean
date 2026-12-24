import P196.NeutralNineRightWidthSix.DataGenerated00
import P196.NeutralNineRightWidthSix.DataGenerated01
import P196.NeutralNineRightWidthSix.DataGenerated02
import P196.NeutralNineRightWidthSix.DataGenerated03
import P196.NeutralNineRightWidthSix.DataGenerated04
import P196.NeutralNineRightWidthSix.DataGenerated05
import P196.NeutralNineRightWidthSix.DataGenerated06
import P196.NeutralNineRightWidthSix.DataGenerated07
import P196.NeutralNineRightWidthSix.DataGenerated08
import P196.NeutralNineRightWidthSix.DataGenerated09
import P196.NeutralNineRightWidthSix.DataGenerated10
import P196.NeutralNineRightWidthSix.DataGenerated11
import P196.NeutralNineRightWidthSix.DataGenerated12
import P196.NeutralNineRightWidthSix.DataGenerated13
import P196.NeutralNineRightWidthSix.DataGenerated14
import P196.NeutralNineRightWidthSix.DataGenerated15
import P196.NeutralNineRightWidthSix.DataGenerated16
import P196.NeutralNineRightWidthSix.DataGenerated17
import P196.NeutralNineRightWidthSix.DataGenerated18

namespace NeutralNineRightWidthSix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/- Exact original literal order, through 361 bounded prefix groups.
No candidate search is performed by the source generator. -/
def roots : List (List Nat) :=
  DataRep.A00.rows ++ DataRep.A01.rows ++ DataRep.A02.rows ++ DataRep.A03.rows ++ DataRep.A04.rows ++ DataRep.A05.rows ++ DataRep.A06.rows ++ DataRep.A07.rows ++ DataRep.A08.rows ++ DataRep.A09.rows ++ DataRep.A10.rows ++ DataRep.A11.rows ++ DataRep.A12.rows ++ DataRep.A13.rows ++ DataRep.A14.rows ++ DataRep.A15.rows ++ DataRep.A16.rows ++ DataRep.A17.rows ++ DataRep.A18.rows

theorem roots_generated : roots=generatedRoots := by
  rw [DataRep.generatedRoots_decompose]
  simp only [roots, DataRep.A00.rows_generated, DataRep.A01.rows_generated, DataRep.A02.rows_generated, DataRep.A03.rows_generated, DataRep.A04.rows_generated, DataRep.A05.rows_generated, DataRep.A06.rows_generated, DataRep.A07.rows_generated, DataRep.A08.rows_generated, DataRep.A09.rows_generated, DataRep.A10.rows_generated, DataRep.A11.rows_generated, DataRep.A12.rows_generated, DataRep.A13.rows_generated, DataRep.A14.rows_generated, DataRep.A15.rows_generated, DataRep.A16.rows_generated, DataRep.A17.rows_generated, DataRep.A18.rows_generated,
    DataRep.range19_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem roots_length : roots.length = 15610 := by
  simp only [roots, List.length_append,
    DataRep.A00.rows_length, DataRep.A01.rows_length, DataRep.A02.rows_length, DataRep.A03.rows_length, DataRep.A04.rows_length, DataRep.A05.rows_length, DataRep.A06.rows_length, DataRep.A07.rows_length, DataRep.A08.rows_length, DataRep.A09.rows_length, DataRep.A10.rows_length, DataRep.A11.rows_length, DataRep.A12.rows_length, DataRep.A13.rows_length, DataRep.A14.rows_length, DataRep.A15.rows_length, DataRep.A16.rows_length, DataRep.A17.rows_length, DataRep.A18.rows_length]

def chunk (i : Nat) : List (List Nat) := (roots.drop (32*i)).take 32

theorem roots_partition : roots=chunk 0++chunk 1++chunk 2++chunk 3++chunk 4++chunk 5++chunk 6++chunk 7++chunk 8++chunk 9++chunk 10++chunk 11++chunk 12++chunk 13++chunk 14++chunk 15++chunk 16++chunk 17++chunk 18++chunk 19++chunk 20++chunk 21++chunk 22++chunk 23++chunk 24++chunk 25++chunk 26++chunk 27++chunk 28++chunk 29++chunk 30++chunk 31++chunk 32++chunk 33++chunk 34++chunk 35++chunk 36++chunk 37++chunk 38++chunk 39++chunk 40++chunk 41++chunk 42++chunk 43++chunk 44++chunk 45++chunk 46++chunk 47++chunk 48++chunk 49++chunk 50++chunk 51++chunk 52++chunk 53++chunk 54++chunk 55++chunk 56++chunk 57++chunk 58++chunk 59++chunk 60++chunk 61++chunk 62++chunk 63++chunk 64++chunk 65++chunk 66++chunk 67++chunk 68++chunk 69++chunk 70++chunk 71++chunk 72++chunk 73++chunk 74++chunk 75++chunk 76++chunk 77++chunk 78++chunk 79++chunk 80++chunk 81++chunk 82++chunk 83++chunk 84++chunk 85++chunk 86++chunk 87++chunk 88++chunk 89++chunk 90++chunk 91++chunk 92++chunk 93++chunk 94++chunk 95++chunk 96++chunk 97++chunk 98++chunk 99++chunk 100++chunk 101++chunk 102++chunk 103++chunk 104++chunk 105++chunk 106++chunk 107++chunk 108++chunk 109++chunk 110++chunk 111++chunk 112++chunk 113++chunk 114++chunk 115++chunk 116++chunk 117++chunk 118++chunk 119++chunk 120++chunk 121++chunk 122++chunk 123++chunk 124++chunk 125++chunk 126++chunk 127++chunk 128++chunk 129++chunk 130++chunk 131++chunk 132++chunk 133++chunk 134++chunk 135++chunk 136++chunk 137++chunk 138++chunk 139++chunk 140++chunk 141++chunk 142++chunk 143++chunk 144++chunk 145++chunk 146++chunk 147++chunk 148++chunk 149++chunk 150++chunk 151++chunk 152++chunk 153++chunk 154++chunk 155++chunk 156++chunk 157++chunk 158++chunk 159++chunk 160++chunk 161++chunk 162++chunk 163++chunk 164++chunk 165++chunk 166++chunk 167++chunk 168++chunk 169++chunk 170++chunk 171++chunk 172++chunk 173++chunk 174++chunk 175++chunk 176++chunk 177++chunk 178++chunk 179++chunk 180++chunk 181++chunk 182++chunk 183++chunk 184++chunk 185++chunk 186++chunk 187++chunk 188++chunk 189++chunk 190++chunk 191++chunk 192++chunk 193++chunk 194++chunk 195++chunk 196++chunk 197++chunk 198++chunk 199++chunk 200++chunk 201++chunk 202++chunk 203++chunk 204++chunk 205++chunk 206++chunk 207++chunk 208++chunk 209++chunk 210++chunk 211++chunk 212++chunk 213++chunk 214++chunk 215++chunk 216++chunk 217++chunk 218++chunk 219++chunk 220++chunk 221++chunk 222++chunk 223++chunk 224++chunk 225++chunk 226++chunk 227++chunk 228++chunk 229++chunk 230++chunk 231++chunk 232++chunk 233++chunk 234++chunk 235++chunk 236++chunk 237++chunk 238++chunk 239++chunk 240++chunk 241++chunk 242++chunk 243++chunk 244++chunk 245++chunk 246++chunk 247++chunk 248++chunk 249++chunk 250++chunk 251++chunk 252++chunk 253++chunk 254++chunk 255++chunk 256++chunk 257++chunk 258++chunk 259++chunk 260++chunk 261++chunk 262++chunk 263++chunk 264++chunk 265++chunk 266++chunk 267++chunk 268++chunk 269++chunk 270++chunk 271++chunk 272++chunk 273++chunk 274++chunk 275++chunk 276++chunk 277++chunk 278++chunk 279++chunk 280++chunk 281++chunk 282++chunk 283++chunk 284++chunk 285++chunk 286++chunk 287++chunk 288++chunk 289++chunk 290++chunk 291++chunk 292++chunk 293++chunk 294++chunk 295++chunk 296++chunk 297++chunk 298++chunk 299++chunk 300++chunk 301++chunk 302++chunk 303++chunk 304++chunk 305++chunk 306++chunk 307++chunk 308++chunk 309++chunk 310++chunk 311++chunk 312++chunk 313++chunk 314++chunk 315++chunk 316++chunk 317++chunk 318++chunk 319++chunk 320++chunk 321++chunk 322++chunk 323++chunk 324++chunk 325++chunk 326++chunk 327++chunk 328++chunk 329++chunk 330++chunk 331++chunk 332++chunk 333++chunk 334++chunk 335++chunk 336++chunk 337++chunk 338++chunk 339++chunk 340++chunk 341++chunk 342++chunk 343++chunk 344++chunk 345++chunk 346++chunk 347++chunk 348++chunk 349++chunk 350++chunk 351++chunk 352++chunk 353++chunk 354++chunk 355++chunk 356++chunk 357++chunk 358++chunk 359++chunk 360++chunk 361++chunk 362++chunk 363++chunk 364++chunk 365++chunk 366++chunk 367++chunk 368++chunk 369++chunk 370++chunk 371++chunk 372++chunk 373++chunk 374++chunk 375++chunk 376++chunk 377++chunk 378++chunk 379++chunk 380++chunk 381++chunk 382++chunk 383++chunk 384++chunk 385++chunk 386++chunk 387++chunk 388++chunk 389++chunk 390++chunk 391++chunk 392++chunk 393++chunk 394++chunk 395++chunk 396++chunk 397++chunk 398++chunk 399++chunk 400++chunk 401++chunk 402++chunk 403++chunk 404++chunk 405++chunk 406++chunk 407++chunk 408++chunk 409++chunk 410++chunk 411++chunk 412++chunk 413++chunk 414++chunk 415++chunk 416++chunk 417++chunk 418++chunk 419++chunk 420++chunk 421++chunk 422++chunk 423++chunk 424++chunk 425++chunk 426++chunk 427++chunk 428++chunk 429++chunk 430++chunk 431++chunk 432++chunk 433++chunk 434++chunk 435++chunk 436++chunk 437++chunk 438++chunk 439++chunk 440++chunk 441++chunk 442++chunk 443++chunk 444++chunk 445++chunk 446++chunk 447++chunk 448++chunk 449++chunk 450++chunk 451++chunk 452++chunk 453++chunk 454++chunk 455++chunk 456++chunk 457++chunk 458++chunk 459++chunk 460++chunk 461++chunk 462++chunk 463++chunk 464++chunk 465++chunk 466++chunk 467++chunk 468++chunk 469++chunk 470++chunk 471++chunk 472++chunk 473++chunk 474++chunk 475++chunk 476++chunk 477++chunk 478++chunk 479++chunk 480++chunk 481++chunk 482++chunk 483++chunk 484++chunk 485++chunk 486++chunk 487 := by
  have hlen : roots.length ≤ 32*488 := by
    rw [roots_length]
    decide
  have h := DataRep.partition_of_length_le roots 32 488 hlen
  change roots = (List.range 488).flatMap chunk at h
  simpa only [DataRep.range488_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc] using h

#print axioms generated_mem
#print axioms roots_generated
#print axioms roots_length
#print axioms roots_partition
end NeutralNineRightWidthSix
