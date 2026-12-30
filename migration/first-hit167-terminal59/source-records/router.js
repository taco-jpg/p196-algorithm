return function route(row,C){
const p=row.path,a=p.split("/"),g=a[2],tail=a.slice(3).join("/"),I=C.infrastructure,F=C.first_hit,out=(path,status)=>({canonical_path:path,status_policy:status});
function firstModule(name){
const n=name.replace(/\.lean(?:\.txt)?$/,"");
if(n.startsWith("Actual196SourceNine"))return "source-nine/"+(n.includes("ReversePair")?"reverse-seventh-pair":n.includes("NinthNine")?"ninth-nine":n.includes("SelectedNinth")?"selected-ninth":"eighth-column");
if(n.includes("OneThreeSixEightThirteenSeventeenIncoming"))return "one-three-six-eight-thirteen-seventeen/incoming-family";
if(n.includes("TenElevenFourThirteen"))return "ten-eleven-four-thirteen-obstruction";
if(n.includes("TenTwoFourUpperFifth"))return "ten-two-four/upper-fifth";
if(n.includes("TenTwoThirteenSix"))return "ten-two-thirteen/sixth";
if(n.includes("JZeroCaseThree"))return "c2-b-one/j-zero/third-form";
if(n.includes("JZeroCaseFour"))return "c2-b-one/j-zero/fourth-form";
if(n.includes("JZeroCaseOne"))return "c2-b-one/j-zero/first-form-growing";
if(n.includes("JZeroFirstGrowing"))return "c2-b-one/j-zero/first-form-growing/"+(n.includes("NinePort")?"ninth-port":"eighth-column");
if(n.includes("HNine")||n.includes("InnerNine"))return "c2-b-one/nongrowing/nine-history/"+((n.includes("ParentEight")||n.includes("EighthParent"))?"parent-eighth-column":n.includes("Eighth")?"eighth-column":"seventh-column");
throw Error("unclassified first-hit module "+name);
}
if(p.startsWith(".github/workflows/")){if(!C.workflows[a[2]])throw Error("unknown workflow "+p);return out(C.workflows[a[2]],"workflow");}
if(g==="2fda-native-symbolic"){
const sub=a[3],rest=a.slice(4).join("/"),hosted=sub.match(/^checkpoint162_hosted(099|100|101)$/);
if(hosted){const n=hosted[1];if((rest.startsWith("source/P196/")||rest.startsWith("original/evidence/controls/"))&&/\.lean$/.test(p))return out(F+"/"+firstModule(a.at(-1))+"/verification-history/original"+n+"/source-inputs/"+a.at(-1),"firsthit");const oldName="2fda-checkpoint162-native.yml",historicalRest=rest.endsWith(oldName)?rest.slice(0,-oldName.length)+"WORKFLOW.yml":rest;return out(I+"/first-hit-seventeen/original"+n+"/through-continuation167/"+historicalRest,"firsthit");}
if(sub!=="checkpoint162_cp167")throw Error("unknown first-hit packet "+p);
const f=a[4],base=I+"/first-hit-seventeen/research-accounting/continuation167/";
if(f==="CommonJ")return out(F+"/ten-two-four/common-predecessor/source-history/continuation167/"+a.slice(5).join("/"),"firsthit");
if(f.startsWith("CommonJNonGrowing"))return out(F+"/ten-two-four/common-predecessor/source-history/continuation167/"+f.replace("CommonJNonGrowing","NongrowingCertificate"),"firsthit");
if(f==="H9ParentEighth")return out(F+"/c2-b-one/nongrowing/nine-history/parent-eighth-column/source-history/continuation167/"+a.slice(5).join("/"),"firsthit");
if(f==="H9ParentEighthIndex.json")return out(F+"/c2-b-one/nongrowing/nine-history/parent-eighth-column/source-history/continuation167/PARENT_INDEX.json","firsthit");
if(f.startsWith("IncomingIUnique"))return out(F+"/one-three-six-eight-thirteen-seventeen/incoming-uniqueness/source-history/continuation167/"+f.replace("IncomingIUnique","IncomingUniqueness"),"firsthit");
if(f.startsWith("RootSourceNineReversePair"))return out(F+"/source-nine/reverse-seventh-pair/source-history/continuation167/"+f.replace("RootSourceNineReversePair","ReversePair"),"firsthit");
if(f.startsWith("TenTwoFourD1"))return out(F+"/ten-two-four/upper-fifth/verification-history/continuation167/"+f.replace("TenTwoFourD1","UpperFifth"),"firsthit");
if(f.startsWith("TenTwoThirteen"))return out(F+"/ten-two-thirteen/sixth/verification-history/continuation167/"+f.replace("TenTwoThirteen","SixthColumn"),"firsthit");
const native=f.match(/^Native(099|100|101)(.+)$/);if(native)return out(I+"/first-hit-seventeen/original"+native[1]+"/reconciliation/continuation167/"+native[2],"firsthit");
const account=f.match(/^(basis|ledger)(099|100)\.json$/);if(account)return out(I+"/first-hit-seventeen/original"+account[2]+"/reconciliation/continuation167/"+account[1].toUpperCase()+".json","firsthit");
return out(base+rest,"firsthit");
}
const def=C.groups[g];if(!def)throw Error("unknown original group "+g);
if(def.modified_status_subdir&&row.kind==="M"&&tail==="NATIVE_STATUS.json")return out(def.path+"/"+def.modified_status_subdir+"/"+tail,def.status);
if(g==="494839-stock4-selected-history-bridge-reuse"&&tail.startsWith("sources/")){
const name=a.at(-1);
if(tail.includes("/Agent104P620Witness/"))return out("research/certificates/palindrome-witnesses/source-history/stock-four-bridge-custody/"+name,"stock4");
if(tail.includes("/Agent107FoldedTransducer/"))return out("research/digit-arithmetic/folded-transducers/source-history/stock-four-bridge-custody/TransducerDefinitions.lean","stock4");
if(tail.includes("/Foundations/"))return out("research/foundations/digit-sums/source-history/stock-four-bridge-custody/"+name,"stock4");
return out(def.path+"/sources/"+name,"stock4");
}
if(["494839-terminal69-seventh-four-nine-excluded","494839-terminal69-seventh-nine-excluded"].includes(g)&&/\.lean$/.test(p))return out(def.path+"/sources/"+a.at(-1),def.status);
return out(def.path+"/"+tail,def.status);
};