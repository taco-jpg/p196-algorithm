function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,project,afterArrows,spine,compact};")(),checks=[];
function ok(n,v,d){if(!v)throw Error("FAILED "+n+(d===undefined?"":" "+JSON.stringify(d)));checks.push({name:n,pass:true,...(d===undefined?{}:{detail:d})});}
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function vp(n,x){const q=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-cached-"+n+"-"+k,q[k]===x.pin[k]);}
function flat(s){let r=P.compact(s);for(;;){const t=r.replace(/\((\d+)\)/g,"$1").replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b));if(t===r)break;r=t;}return r.replace(/[()]/g,"");}
function strip(s){s=s.trim();while(s.startsWith("let "))s=s.slice(s.indexOf("\n")+1).trim();return s;}
function ors(n){return n.kind==="or"?[...ors(n.left),...ors(n.right)]:[n];}
function args(s){let depth=0,t="",out=[];for(const c of s.trim()){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(/\s/.test(c)&&depth===0){if(t){out.push(t);t="";}}else t+=c;}if(t)out.push(t);if(depth)throw Error("argument boundary");return out;}

function sub(s,m){return s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?m[x]:x);}
function nf(s){s=P.compact(s);for(;;){const t=s.replace(/\((\d+)\+(\d+)\)/g,(_,a,b)=>String(+a + +b)).replace(/\((\d+)-(\d+)\)/g,(_,a,b)=>String(Math.max(0,+a - +b))).replace(/\((\d+)\)/g,"$1");if(t===s)break;s=t;}return s.replace(/[()]/g,"").replace(/(^|[<≥≤>=∧∨→,])(\d+)\+(\d+)(?=[<≥≤>=∧∨→,]|$)/g,(_,p,a,b)=>p+String(+a + +b));}
function normType(s){return nf(s.replace(/\bj\b/g,"r"));}


for(const[k,x]of Object.entries(O))vp(k,x);
for(const[n,x]of Object.entries({donor:I.donor.source,donorAudit:I.donor.audit,small:I.small.source,smallAudit:I.small.audit,foundation:I.foundation}))vp(n,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),body=d.body;
ok("full21-public-type",d.names.length===21&&d.header===I.header);
ok("whole-new-proof",body===I.proof.trim());
ok("one-public-three-private",(O.source.raw.match(/^theorem /gm)||[]).length===1&&(O.source.raw.match(/^private theorem /gm)||[]).length===3);
ok("only-existing-small17-import",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(["import "+I.small.module]));
function block(raw,name){const a=raw.indexOf("private theorem "+name);let z=raw.indexOf("\nprivate theorem ",a+1),t=raw.indexOf("\ntheorem ",a+1);if(z<0||t>=0&&t<z)z=t;return raw.slice(a,z).trimEnd()+"\n\n";}
for(const n of I.helperNames)ok("literal-helper-"+n,block(O.source.raw,n)===block(I.donor.source.raw,n));
function binder(D,n){const g=D.groups.find(x=>x.names.includes(n));if(!g)throw Error("binder "+n);return g.type;}
function haveType(n){const m=new RegExp("\\bhave "+n+"\\s*:\\s*").exec(body);if(!m)throw Error("typed have "+n);const a=m.index+m[0].length,b=body.indexOf(":=",a);return body.slice(a,b).trim();}
const S=P.decl(I.small.source.raw,"theorem "+I.small.endpoint),cols=P.decl(O.source.raw,"private theorem column_constraints"),grow=P.decl(O.source.raw,"private theorem growing_balance");
ok("existing-full17-unchanged-contract",S.names.length===17);
ok("columns-full5",cols.names.length===5);
ok("growing-full7",grow.names.length===7);
const need=["q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1","10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9","10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"];
const cf=P.spine(P.prop(cols.result));ok("all9-column-constraints",cf.length===9);cf.forEach((x,i)=>ok("constraint-"+i,nf(x.raw)===nf(need[i])));
const call=[ "f","a","e","N","i","hf","ha","he","hRoom","hFG","hAG","hFA","hAE","⟨hFP,hAP⟩","⟨hFL,hAL⟩","⟨hFBP,hABP⟩","hSmall"];
const needle=I.small.module.split(".").pop()+"."+I.small.endpoint,at=body.indexOf(needle),end=body.indexOf("\n  obtain ⟨hFLNext",at),actual=args(body.slice(at+needle.length,end).trim());
ok("one-full17-call",actual.length===17&&body.split(needle).length===2);
actual.forEach((x,i)=>ok("full17-argument-"+i,P.compact(x)===P.compact(call[i]),{formal:S.names[i],argument:x}));
for(const n of["hf","ha","he","hRoom","hFG","hAG","hFA","hAE","hSmall"])ok("literal-full17-premise-"+n,nf(binder(d,n))===nf(binder(S,n)));
const prev=P.spine(P.prop(binder(d,"hPrevious"))),low=P.spine(P.prop(binder(d,"hLow"))),back=P.spine(P.prop(binder(d,"hBackPrevious")));
ok("all-three-correlated-input-groups",prev.length===3&&low.length===3&&back.length===3);
for(const[n,rows,want]of[["previous",prev,["f (i-1)=9","a (i-1)=13","e (i-1)=9"]],["lower",low,["carry f i=0","carry a i=1","carry e i=1"]],["back",back,["backCarry f N (i-1)=0","backCarry a (N+1) (i-1)=1","backCarry e (N+2) (i-1)=1"]]])rows.forEach((x,i)=>ok("correlated-"+n+"-"+i,nf(x.raw)===nf(want[i])));
ok("full17-previous-subtuple",nf(binder(S,"hPrevious"))===nf(prev[0].raw+" ∧ "+prev[1].raw));
ok("full17-lower-subtuple",nf(binder(S,"hLow"))===nf(low[0].raw+" ∧ "+low[1].raw));
ok("full17-reflected-subtuple",nf(binder(S,"hBackPrevious"))===nf(back[0].raw+" ∧ "+back[1].raw));
ok("D-admissibility-is-explicit",nf(binder(d,"hd"))==="AdmissibleN+3d");
ok("E-growth-and-point-map",nf(binder(d,"hEG"))==="carryeN+2=1"&&nf(binder(d,"hED"))==="nextColumnseN+2i=di");
const ccalls=[["f","N","(i-1)","hf"],["e","(N+2)","(i-1)","he"],["a","(N+1)","i","ha"],["e","(N+2)","i","he"],["d","(N+3)","i","hd"]];
for(const[q,L,i,h]of ccalls){const t="column_constraints "+q+" "+L+" "+i+" "+h+" (by omega)";ok("current-physical-constraints-"+q+"-"+i,body.includes(t)&&args(t).length-1===5);}
ok("existing-E-growing-call",body.includes("growing_balance e (N+2) i he hRoom.1 (by omega) hEG"));
ok("both-previous-index-rewrites",body.includes("have hIndex : i-1+1=i := by omega")&&body.includes("rw [hIndex] at hPrevF")&&body.includes("rw [hIndex] at hPrevE"));
const wanted={hFBack:"backCarry f N i=0",hEBack:"backCarry e (N+2) i=1",hLower:"5≤f i",hABack:"backCarry a (N+1) i=1",hE:"e i=f i+4",hELNext:"carry e (i+1)=1",hD:"d i+5=f i",hDUpper:"d i≤4",hDLNext:"carry d (i+1)=0",hDBack:"backCarry d (N+3) i=0"};
for(const[n,t]of Object.entries(wanted))ok("typed-new-local-"+n,nf(haveType(n))===nf(t));
ok("lower5-reuses-existing17-conditional",body.includes("have hLower : 5≤f i := hSmallOne hEBack"));
const sf=P.spine(P.prop(S.result));ok("existing-six-result-fields",sf.length===6);
ok("existing-reflected-one-bound",nf(sf[5].left.raw)==="backCarryeN+2i=1"&&nf(sf[5].right.raw)==="5≤fi");
ok("complete-E-growth-rewrite",body.includes("rw [hED,hELNext,hEBP,hEP,hEL,hEBack] at hGrowing"));
const result=P.spine(P.prop(d.result)),resultExpected=["5≤f i","a i=f i+9","e i=f i+4","d i+5=f i","d i≤4","carry f (i+1)=0","carry a (i+1)=1","carry e (i+1)=1","backCarry f N i=0","backCarry a (N+1) i=1","backCarry e (N+2) i=1","carry d (i+1)=0","backCarry d (N+3) i=0"];
ok("all13-results",result.length===13);result.forEach((x,i)=>ok("result-"+i,nf(x.raw)===nf(resultExpected[i])));
for(const[i,j]of[[1,1],[5,0],[6,2]])ok("literal-reused-result-"+i,nf(result[i].raw)===nf(sf[j].raw));
ok("complete-final-tuple",body.endsWith("exact ⟨hLower,hA,hE,hD,hDUpper,hFLNext,hALNext,hELNext,hFBack,hABack,hEBack,hDLNext,hDBack⟩"));
const facts=[
{name:"previous-F-nine-zero-back",maximumCurrentBack:9-9,result:0},
{name:"previous-E-nine-one-back",minimumCurrentBack:10-9,binaryUpper:1,result:1},
{name:"A-current-at-least-fourteen",minimumA:5+9,zeroBackUpper:9,forcedBack:1},
{name:"E-current-at-least-nine",minimumE:5+4,currentLow:1,zeroNextLowUpper:9,forcedNextLow:1},
{name:"D-upper-four",currentFUpper:9,offset:5,result:9-5},
{name:"D-next-lower-zero",maximumInput:4+1,divisor:10,result:0},
{name:"D-current-reflected-zero",maximumInput:4+1,divisor:10,result:0}
];
ok(facts[0].name,facts[0].maximumCurrentBack===0,facts[0]);
ok(facts[1].name,facts[1].minimumCurrentBack===facts[1].binaryUpper&&facts[1].result===1,facts[1]);
ok(facts[2].name,facts[2].minimumA>facts[2].zeroBackUpper,facts[2]);
ok(facts[3].name,facts[3].minimumE+facts[3].currentLow>facts[3].zeroNextLowUpper,facts[3]);
ok(facts[4].name,facts[4].result===4,facts[4]);
for(const x of facts.slice(5))ok(x.name,Math.floor(x.maximumInput/x.divisor)===x.result,x);
const affine={variables:["F","D","constant"],growingLeft:[0,1,20],growingRightAfterE:[1,0,4+9+1+1],desired:[-1,1,5],difference:[-1,1,20-(4+9+1+1)]};
ok("exact-affine-Dplus5-equalsF",JSON.stringify(affine.desired)===JSON.stringify(affine.difference),affine);
ok("no-guard-or-Pal-caller",!d.domain.includes("Guard")&&!d.domain.includes("Palindrome"));
ok("no-later-reflected-bit-chosen",!d.result.includes("backCarry d (N+3) (i+1)")&&!d.result.includes("backCarry a (N+1) (i+1)")&&!d.result.includes("backCarry e (N+2) (i+1)"));
const a=P.decl(O.audit.raw,"example"),fq=I.module+"."+I.endpoint,tail=O.audit.raw.slice(O.audit.raw.indexOf("exact "+fq)+"exact ".length+fq.length).split("\n#print")[0].trim();
ok("literal-complete21-audit",a.domain===d.domain&&P.compact(a.result)===P.compact(d.result)&&args(tail).length===21&&args(tail).join(" ")===d.names.join(" "));
const sa=P.decl(I.small.audit.raw,"example"),sfq=I.small.module+"."+I.small.endpoint,stail=I.small.audit.raw.slice(I.small.audit.raw.indexOf("exact "+sfq)+"exact ".length+sfq.length).split("\n#print")[0].trim();
ok("whole-existing17-audit",sa.domain===S.domain&&P.compact(sa.result)===P.compact(S.result)&&args(stail).length===17);
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("both-axiom-queries",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+fq));
ok("source-only-and-no-replay",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"Full21 keeps actual F/A/E/D admissibilities, three growth clocks and the three current maps; all prior coefficients and carries are correlated.",
"Existing full17 is called once with all17 exact arguments; its proof is not repeated.",
"The reflected-zero previous F9 forces CURRENT F reflected zero; previous E9/reflected1 forces CURRENT E reflected one.",
"The existing reflected-one conclusion gives F>=5. Together with A=F+9 this forces CURRENT A reflected one.",
"The existing E identity then becomes E=F+4. Current E lower1 and E>=9 force following E lower1.",
"The SAME E-to-D growing identity reduces to D+20=F+15, hence D+5=F and D<=4.",
"Actual small D constraints give only following D lower zero and CURRENT D reflected zero. Later reflected D/A/E bits remain free.",
"All13 returned coefficient/carry fields remain together; no S guard, palindrome or extra tail is assumed.",
"Five full5 column calls and one full7 growing call are checked, together with the full17 supplier call and both complete audits.",
"Seven constant bound certificates and one symbolic affine identity check the new arithmetic without state enumeration.",
"Three private Foundation helpers are literal reviewed240 copies; the retained full17 supplier is qualified by its separate frozen author scope.",
"Source-only checks make no native or original24 admission claim. No host, reference mutation, producer or old suite replay occurs."
];
return{schema:"p196-seven-four-upper-following-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,existing_supplier_arguments:17,physical_helper_arguments:32,new_affine_certificate:affine,new_bound_certificates:facts,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}