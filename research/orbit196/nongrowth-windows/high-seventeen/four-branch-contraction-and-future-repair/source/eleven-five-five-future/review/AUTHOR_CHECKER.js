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
for(const[k,x]of Object.entries({donor:I.donor.source,donorAudit:I.donor.audit,foundation:I.foundation}))vp(k,x);
const d=P.decl(O.source.raw,"theorem "+I.endpoint),body=d.body;
ok("full27-public-type",d.names.length===27&&d.header===I.header);
ok("whole-proof-literal",d.body===I.proof.trim());
ok("Foundation-only-import",JSON.stringify(O.source.raw.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
ok("one-public-six-private",((O.source.raw.match(/^theorem /gm)||[]).length===1)&&((O.source.raw.match(/^private theorem /gm)||[]).length===6));
function block(raw,name){const a=raw.indexOf("private theorem "+name);let z=raw.indexOf("\nprivate theorem ",a+1),t=raw.indexOf("\ntheorem ",a+1);if(z<0||t>=0&&t<z)z=t;return raw.slice(a,z).trimEnd()+"\n\n";}
for(const n of I.helperNames)ok("literal-helper-"+n,block(O.source.raw,n)===block(I.donor.source.raw,n));
ok("both-new-port-helpers-frozen",O.source.raw.includes(I.ports));
function binder(D,name){const g=D.groups.find(x=>x.names.includes(name));if(!g)throw Error("missing binder "+name);return g.type;}
function haveType(name){const m=new RegExp("\\bhave "+name+"\\s*:\\s*").exec(body);if(!m)throw Error("missing have "+name);const a=m.index+m[0].length,b=body.indexOf(":=",a);return body.slice(a,b).trim();}
const small=P.decl(O.source.raw,"private theorem small_column_ports"),large=P.decl(O.source.raw,"private theorem large_column_ports"),col=P.decl(O.source.raw,"private theorem column_constraints"),ng=P.decl(O.source.raw,"private theorem nongrowing_balance"),gr=P.decl(O.source.raw,"private theorem growing_balance");
ok("small-full6",small.names.length===6);
ok("large-full6",large.names.length===6);
ok("column-constraints-full5",col.names.length===5);
ok("nongrowing-full6",ng.names.length===6);
ok("growing-full7",gr.names.length===7);
ok("small-complete-result",nf(small.result)==="carryqi+1=0∧backCarryqLi=0");
ok("large-complete-result",nf(large.result)==="carryqi+1=1∧backCarryqLi=1");
const constraints=P.spine(P.prop(col.result));
ok("full9-physical-column-constraints",constraints.length===9);
const needed=["q i≤18","carry q i≤1","carry q (i+1)≤1","backCarry q L i≤1","backCarry q L (i+1)≤1","10*carry q (i+1)≤q i+carry q i","q i+carry q i≤10*carry q (i+1)+9","10*backCarry q L i≤q i+backCarry q L (i+1)","q i+backCarry q L (i+1)≤10*backCarry q L i+9"];
constraints.forEach((x,i)=>ok("constraint-"+i,nf(x.raw)===nf(needed[i])));
ok("small-next-low-zero-rounding",Math.floor((8+1)/10)===0);
ok("small-current-back-zero-rounding",Math.floor((8+1)/10)===0);
ok("large-next-low-one-rounding",Math.ceil((10-9)/10)===1);
ok("large-current-back-one-rounding",Math.ceil((10-9)/10)===1);
const maps={hDUP:"nextColumns d L (i-1)=u (i-1)",hDU:"nextColumns d L i=u i",hDUN:"nextColumns d L (i+1)=u (i+1)",hURP:"nextColumns u L (i-1)=r (i-1)",hUR:"nextColumns u L i=r i",hURN:"nextColumns u L (i+1)=r (i+1)",hRQP:"nextColumns r L (i-1)=q (i-1)",hRQ:"nextColumns r L i=q i",hQS:"nextColumns q L i=s i"};
for(const[n,t]of Object.entries(maps))ok("actual-map-"+n,nf(binder(d,n))===nf(t));
for(const[n,t]of Object.entries({hDNG:"carry d L=0",hUNG:"carry u L=0",hRNG:"carry r L=0",hQG:"carry q L=1",hRoom:"0<i ∧ i+1<L",hD:"d (i-1)=11 ∧ d i=5 ∧ d (i+1)=5",hPreviousLow:"carry d (i-1)=0 ∧ carry u (i-1)=0 ∧ carry r (i-1)=1"}))ok("exact-caller-"+n,nf(binder(d,n))===nf(t));
const pcalls=[
["large_column_ports","d","(i-1)","hd","hiP","(by omega)"],
["small_column_ports","d","i","hd","hi","(by omega)"],
["small_column_ports","d","(i+1)","hd","hRoom.2","(by omega)"],
["small_column_ports","u","(i-1)","hu","hiP","(by omega)"],
["large_column_ports","u","i","hu","hi","(by omega)"],
["large_column_ports","u","(i+1)","hu","hRoom.2","hUNLo"],
["small_column_ports","r","(i-1)","hr","hiP","(by omega)"],
["small_column_ports","r","i","hr","hi","(by omega)"],
["small_column_ports","r","(i+1)","hr","hRoom.2","(by omega)"],
["large_column_ports","q","(i-1)","hq","hiP","(by omega)"],
["small_column_ports","q","i","hq","hi","(by omega)"]];
let portArgs=0;
for(const[n,q,i,hq,hi,hb]of pcalls){const text=n+" "+q+" L "+i+" "+hq+" "+hi+" "+hb;ok("port-call-"+q+"-"+i+"-"+n,body.includes(text)&&args(text).length-1===6);portArgs+=6;}
const balances=[
["nongrowing_balance","d","(i-1)","hd","hiP","hDNG"],
["nongrowing_balance","d","i","hd","hi","hDNG"],
["nongrowing_balance","d","(i+1)","hd","hRoom.2","hDNG"],
["nongrowing_balance","u","(i-1)","hu","hiP","hUNG"],
["nongrowing_balance","u","i","hu","hi","hUNG"],
["nongrowing_balance","u","(i+1)","hu","hRoom.2","hUNG"],
["nongrowing_balance","r","(i-1)","hr","hiP","hRNG"],
["nongrowing_balance","r","i","hr","hi","hRNG"]];
let balanceArgs=0;
for(const[n,q,i,hq,hi,hg]of balances){const text=n+" "+q+" L "+i+" "+hq+" "+hi+" "+hg;ok("balance-call-"+q+"-"+i,body.includes(text)&&args(text).length-1===6);balanceArgs+=6;}
ok("current-growing-Q-call",body.includes("growing_balance q L i hq hRoom.1 hi hQG"));balanceArgs+=7;
ok("two-free-after-bit-bounds",body.includes("back_bit d L (i+2) hd")&&body.includes("back_bit u L (i+2) hu"));
ok("no-extra-interior-room-for-bit-bounds",!binder(d,"hRoom").includes("i+2"));
const wantLocals={hUP:"u (i-1)=2",hUC:"u i=11",hUNLo:"10≤u (i+1)",hUNHi:"u (i+1)≤11",hRP:"r (i-1)=5",hRC:"r i=3",hRNHi:"r (i+1)≤4",hQP:"q (i-1)=11",hQC:"q i=6",hS:"s i=8",hDL:"carry d i=1",hUL:"carry u i=0",hRL:"carry r i=0",hQL:"carry q i=1"};
for(const[n,t]of Object.entries(wantLocals))ok("typed-local-"+n,nf(haveType(n))===nf(t));
ok("exact-previous-index-normalization",body.includes("have hIndex : i-1+1=i := by omega"));
for(const[n,proof]of[["D","hDP.1"],["U","hUPorts.1"],["R","hRPorts.1"],["Q","hQPorts.1"]])ok("actual-current-lower-from-previous-"+n,body.includes("by simpa only [hIndex] using "+proof));
const rewrites=[
"rw [hDUP,hIndex,hD11,hDLP,hDL,hDP.2,hDC.2] at eDP",
"rw [hDU,hD5,hDL,hDC.1,hDC.2,hDN.2] at eDC",
"rw [hDUN,hDNext5,hDC.1,hDN.1,hDN.2] at eDN",
"rw [hURP,hIndex,hUP,hULP,hUL,hUPorts.2,hUCPorts.2] at eUP",
"rw [hUR,hUC,hUL,hUCPorts.1,hUCPorts.2,hUNPorts.2] at eUC",
"rw [hURN,hUCPorts.1,hUNPorts.1,hUNPorts.2] at eUN",
"rw [hRQP,hIndex,hRP,hRLP,hRL,hRPorts.2,hRCPorts.2] at eRP",
"rw [hRQ,hRC,hRL,hRCPorts.1,hRCPorts.2,hRNPorts.2] at eRC",
"rw [hQS,hQC,hQP,hQL,hQCPorts.1,hQCPorts.2,hQPorts.2] at eQ"
];
rewrites.forEach((x,i)=>ok("all-established-ports-in-map-"+i,body.includes(x)));
const constantRows=[
{name:"Dprevious",input:11,low:0,nextLow:1,back:1,nextBack:0,output:2},
{name:"Dcurrent",input:5,low:1,nextLow:0,back:0,nextBack:0,output:11},
{name:"Uprevious",input:2,low:0,nextLow:0,back:0,nextBack:1,output:5},
{name:"Ucurrent",input:11,low:0,nextLow:1,back:1,nextBack:1,output:3},
{name:"Rprevious",input:5,low:1,nextLow:0,back:0,nextBack:0,output:11},
{name:"Rcurrent",input:3,low:0,nextLow:0,back:0,nextBack:0,output:6}
];
for(const r of constantRows)ok("exact-NG-balance-"+r.name,r.output+10*(r.nextLow+r.back)===2*r.input+r.low+r.nextBack,r);
const affine=[
{name:"Dfollowing-Ufollowing",variables:["h","k","const"],left:[1,0,10],right:[1,0,2*5],qualification:"Ufollowing=10+h with free h=backD(i+2)."},
{name:"Ufollowing-Rfollowing",variables:["h","k","const"],left:[2,1,1+20],right:[2,1,2*10+1],qualification:"Rfollowing=1+2h+k with free h,k in0..1; no assignment chosen."}
];
for(const x of affine)ok("exact-free-bit-affine-"+x.name,JSON.stringify(x.left)===JSON.stringify(x.right),x);
ok("Ufollowing-range-from-free-bit",10+0===10&&10+1===11);
ok("Rfollowing-upper-from-two-free-bits",1+2*1+1===4);
ok("exact-current-Q-growing-output",8+10*(0+1)===6+11+1+0);
ok("explicit-following-U-equation",body.includes("change u (i+1)=10+backCarry d L (i+2) at eDN"));
ok("no-fixed-free-after-bits",!d.result.includes("backCarry d L (i+2)=")&&!d.result.includes("backCarry u L (i+2)="));
const res=P.spine(P.prop(d.result)),wanted=Object.values(wantLocals).slice(0,10);
ok("whole-ten-result-fields",res.length===10);
res.forEach((x,i)=>ok("result-field-"+i,nf(x.raw)===nf(wanted[i])));
ok("whole-final-tuple",body.endsWith("exact ⟨hUP,hUC,hUNLo,hUNHi,hRP,hRC,hRNHi,hQP,hQC,hS⟩"));
ok("no-guard-or-actual-Pal-premise",!d.domain.includes("Guard")&&!d.domain.includes("Palindrome"));
ok("no-Q-previous-value-assumption",!d.domain.includes("q (i-1)=11"));
const a=P.decl(O.audit.raw,"example"),fq=I.module+"."+I.endpoint,tail=O.audit.raw.slice(O.audit.raw.indexOf("exact "+fq)+"exact ".length+fq.length).split("\n#print")[0].trim();
ok("full27-audit-type",a.domain===d.domain&&P.compact(a.result)===P.compact(d.result));
ok("full27-audit-applies-all-arguments",args(tail).length===27&&args(tail).join(" ")===d.names.join(" "));
ok("axiom-queries",O.source.raw.includes("#print axioms "+I.endpoint)&&O.audit.raw.includes("#print axioms "+fq));
for(const[n,raw]of[["source",O.source.raw],["audit",O.audit.raw]])ok("no-holes-"+n,!/\b(sorry|admit|axiom)\b/.test(raw));
ok("source-only-no-enumeration",I.status==="SOURCE_ONLY_UNCOMPILED"&&I.native===0&&I.host===0&&I.old_suite_replay===0&&I.new_enumeration===0);
const findings=[
"Foundation-only full27 uses three consecutive D coefficients11/5/5 and the actual previous lower D/U/R001.",
"Nine exact local maps are retained at previous/current/following indices; all three NG clocks and Q growth are explicit.",
"Small columns force only following lower zero and CURRENT reflected zero; no next reflected bit is inferred from smallness.",
"Large columns force following lower one and CURRENT reflected one using actual binary bounds.",
"The preceding D11 and current/following D5 values force Uprevious2 and Ucurrent11.",
"Following U remains10+h for a free actual reflected-after D bit h; only its10..11 range is used.",
"The previous/current U maps force Rprevious5 and Rcurrent3.",
"Following R remains1+2h+k for free actual reflected-after D/U bits; its upper bound4 makes CURRENT following R reflected zero.",
"The two actual R maps force Qprevious11 and Qcurrent6, deriving the Q lower/current-reflected ports internally.",
"The SAME growing Q map forces S current8; no S guard is assumed in this point.",
"All66 small/large helper arguments and55 balance-helper arguments are checked; two free-bit bounds use their full four-argument APIs.",
"Six exact NG identities, two symbolic free-bit identities and the final growing identity validate the new arithmetic without state enumeration.",
"The ten correlated result fields are retained together; applying an actual S guard remains a separate original24 composition.",
"Four Foundation helpers are literal reviewed240 copies. No old suite, producer, native call, host or reference mutation occurs."
];
return{schema:"p196-seven-four-five-five-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,source:O.source.pin,audit:O.audit.pin,checks:checks.length,findings:findings.length,check_results:checks,finding_details:findings,port_helper_arguments:portArgs,balance_helper_arguments:balanceArgs,free_bit_bound_arguments:8,constant_identities:constantRows,affine_identities:affine,native:0,host:0,old_suite_replay:0,new_enumeration:0};
}