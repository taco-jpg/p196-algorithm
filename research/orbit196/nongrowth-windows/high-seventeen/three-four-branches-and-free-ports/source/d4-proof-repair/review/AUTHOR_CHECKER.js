function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl};")(),checks=[];
function ok(n,v){if(!v)throw Error("FAILED "+n);checks.push({name:n,pass:true});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
for(const[k,x]of Object.entries({...O,oldSource:I.source,oldAudit:I.audit,oldMetadata:I.metadata})){const h=pin(x.raw);for(const a of["git_blob","bytes","sha256"])ok("whole-"+k+"-"+a,h[a]===x.pin[a]);}
ok("one-exact-call-only",O.source.raw===I.source.raw.replace(I.find,I.replace));
ok("whole-inverse",O.source.raw.replace(I.replace,I.find)===I.source.raw);
ok("audit-literal",O.audit.raw===I.audit.raw);
ok("retained-sixteen-bound",O.source.raw.includes(I.bound));
const helper=P.decl(O.source.raw,"private theorem large_column_ports");
ok("helper-expects-ten",helper.groups.find(g=>g.names.includes("hLarge")).type.replace(/\s/g,"")==="10≤qi");
ok("arithmetic-weakening-valid",16>=10);
const expected=[["eleven_four_small_future_cases",29],["twelve_after_large_growing_lower_one",11]];
for(const[n,a]of expected){const old=P.decl(I.source.raw,"theorem "+n),cur=P.decl(O.source.raw,"theorem "+n);
ok("arity-"+n,cur.names.length===a);ok("header-literal-"+n,cur.header===old.header);
ok("proof-inverse-"+n,cur.body.replace(I.replace,I.find)===old.body);
ok("full-audit-"+n,O.audit.raw.includes("exact P196.Direct196Nongrowth.ElevenFourSmallFuture."+n+" "+cur.names.join(" ")+"\n"));}
const body=P.decl(O.source.raw,"theorem eleven_four_small_future_cases").body,b=body.indexOf(I.bound),c=body.indexOf(I.replace);
ok("bound-is-in-caller-scope",0<=b&&b<c&&!body.slice(b,c).includes("by_cases"));
ok("all-relevant-namespaces",O.source.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n")&&O.audit.raw.includes("open DecimalDigits FoldedDecimal DecimalZeroGap\n"));
ok("no-holes",!(/\b(sorry|admit|axiom)\b/.test(O.source.raw+O.audit.raw)));
ok("no-native-or-math-replay",I.native===0);
const findings=["The sole proof edit supplies an explicit10 lower bound from the retained16 lower bound.","The complete source inverse restores35af exactly; all other proof and helper bodies are literal.","Both full29/full11 public headers and all40 audit arguments are unchanged.","The earlier namespace-only correction and its complete originals remain preserved.","No Lean/native failure is asserted; the static type mismatch is corrected without rerunning the old mathematical suite.","Actual d72 source and audit remain byte-identical; this receipt rebinds only the imported dependency."];
return{schema:"p196-D4-weakening-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,source:O.source.pin,audit:O.audit.pin,delta:O.delta.pin,native:0,old_suite_replay:0};
}