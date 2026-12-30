function reviewR8(H,load){
const a=load("semantic_r8_api"),checks=[],check=(n,b,d)=>checks.push({name:n,pass:!!b,...(d?{detail:d}:{})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=t=>({git_blob:H.gitBlobBytes(H.utf8Bytes(t)),bytes:H.byteLength(t),sha256:H.sha256Text(t)}),same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const whole=new Map(a.whole_sources.map(w=>[w.module,w])),reg=new Map(load("registry959").map(w=>[w.module,w]));
for(const w of a.whole_sources){check("whole:"+w.module,same(pin(w.full_source),w.source));check("imports:"+w.module,eq([...w.full_source.matchAll(/^import (\S+)/gm)].map(x=>x[1]),w.imports));}
for(const [i,d]of [...a.own_declarations,...a.called_declarations,...a.inherited_supplier_contracts].entries()){const w=whole.get(d.module);check("contractsource:"+i,w&&same(w.source,d.source));check("contractbody:"+i,w&&w.full_source.includes(d.full_declaration.trimEnd()));if(d.declaration_identity)check("contractidentity:"+i,same(pin(d.full_declaration),d.declaration_identity));}
for(const [i,b]of a.private_helper_bindings.entries()){const owner=whole.get(b.binding_module),target=whole.get(b.target.module);check("privatebinding:"+i,owner&&owner.full_source.includes(b.full_binding.trimEnd()));check("privateowner:"+i,target&&target.full_source.includes(b.target.full_declaration.trimEnd())&&same(target.source,b.target.source));}
for(const x of a.accepted_external_import_boundary){const y=reg.get(x.module);check("acceptedboundary:"+x.module,y&&same(x.source,y.source)&&x.object.sha256===y.object.sha256&&x.object.bytes===y.object.bytes);}
for(const s of a.subjects){const w=whole.get(s.module);check("subjectsource:"+s.module,same(s.source,w.source));check("subjectaudits:"+s.module,eq([...w.full_source.matchAll(/^#print axioms (\S+)/gm)].map(x=>s.namespace+"."+x[1]),s.ordered_audits));check("fresh:"+s.module,!load("consumption582").consumed_source_ids.includes(s.source.git_blob));check("forbidden:"+s.module,!/\b(sorry|admit|native_decide)\b|^\s*axiom\s/m.test(w.full_source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));}
const spec=whole.get("P196.W20ScalarT240.Spec").full_source,rows=JSON.parse(spec.match(/def leftRows : List \(List Nat\) := (\[[\s\S]*?\n\])/)[1]);
const norm=(q,c)=>{const out=[];for(const x of q){out.push((x+c)%10);c=Math.floor((x+c)/10);}return[out,c];};
const low=t=>{const r=rows[t%8],c=norm([...r,...r],0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];};
const high=(t,j)=>{const r=rows[t%8],rr=[...r].reverse(),c=norm([...rr,...rr],0)[1];return norm(r.slice(j%20).reverse(),c)[1];};
const highDigit=(t,j)=>(rows[t%8][j%20]+high(t,j+1))%10;
const step=(t,q,c)=>{const lo=norm(q,low(t))[0],hi=norm([...q].reverse(),c)[0].reverse();return lo.map((x,i)=>x+(t%2?hi[i]:(i===0?highDigit(t,Math.floor((t+3)/4)+19):hi[i-1]))).slice(t%4===0?1:0);};
let count=0,goodCount=0,badCount=0;const survivors=[];
for(let t=0;t<19;t++)for(let bits=0;bits<64;bits++){
 const [e,f,g,h,i,j]=Array.from({length:6},(_,k)=>(bits>>k)&1),u=t%10+(t+e)%10,v=(u+1)%10+7+Math.floor((u+f)/10),w=2*v+g,y=(w+1)%10+(18+Math.floor((w+h)/10))%10,z=(y+1)%10+(y+i)%10,r=z%10+2+Math.floor((z+j)/10);
 const s5=Math.floor((t+e)/10)===1,s7=Math.floor((v+g)/10)===0,s9=Math.floor((y+i)/10)===1;
 check("image5:"+[t,bits],!s5||eq(step(5,[7,10,6,5,8,t],e),[15,0,13,10,17,u]));
 check("image6:"+[t,bits],eq(step(6,[15,0,13,10,17,u],f),[10,6,4,5,9,v]));
 check("image7:"+[t,bits],!s7||eq(step(7,[10,6,4,5,9,v],g),[1,13,8,10,18,w]));
 check("image8:"+[t,bits],w>18||eq(step(8,[1,13,8,10,18,w],h),[5,12,9,10,y]));
 check("image9:"+[t,bits],!s9||eq(step(9,[5,12,9,10,y],i),[11,5,0,2,z]));
 check("image10:"+[t,bits],eq(step(10,[11,5,0,2,z],j),[1,7,5,2,r]));
 const gate=s5&&s7&&s9&&[11,16].includes(r),bad=[9,14].includes(t)&&e===1&&f===0&&g===0&&i===0&&j===0&&u===9&&v===7&&w===14&&y===14&&z===9,good=((t===10&&e===1)||(t===15&&e===0))&&g===0&&i===1&&v===9&&w===18&&y===18&&z===18&&r===11;
 check("complete_selection:"+[t,bits],!gate||(bad||good));
 if(gate){survivors.push({t,e,f,g,h,i,j,u,v,w,y,z,r,arm:bad?"BAD":"GOOD"});if(bad)badCount++;else goodCount++;}count++;
}
for(let l=0;l<=1;l++)check("exceptionallowexit:"+l,norm([15,0,13,10,17,9],l)[1]===1);
check("exact20survivors",survivors.length===20&&badCount===4&&goodCount===16);
const actual=whole.get(a.subjects[1].module).full_source,consumer=whole.get(a.subjects[2].module).full_source;
check("actualdualusesphysicalsamecuts",actual.includes("bad6 (Fcut.symm.trans ff) (Gcut.symm.trans gg)")&&actual.includes("ShiftedColumnDualTrap.shifted_no_dual_trap width (base+6)"));
check("actualretainsoldprofile",actual.includes("prior := old")&&actual.includes("good11 := ⟨j,r,a11,b12,c13,d14,good,jone,rvalue,a11one⟩"));
check("consumerretainsoriginalhistory",consumer.includes("refine ⟨old,?_⟩")&&consumer.includes("simpa only [eight] using old.low_fifth"));
return{schema:"P196_ROOT_INDEPENDENT_R8_SOURCE_PEER_V1",status:"SOURCE_REVIEW_CLOSED_NATIVE_PENDING",subjects:a.subjects,api:"be61a06d247521ac7194312672bb6b48616d098a",index:"ce203b67dc3c7052a63170ffd5ff5cd973308d74",checks,failed_checks:checks.filter(x=>!x.pass),counts:{checks:checks.length,finite_source_cases:count,survivors:survivors.length,bad:badCount,good:goodCount},survivors,bounded_topics:["The six arithmetic image formulas match the exact accepted Spec/partialRaw step throughout the19x64 actual bounded domain.","The complete PURE selection retains four exceptional local assignments; no arithmetic-only exclusion is asserted.","Those exceptional assignments give the SAME actual phase6 prefix[15,0,13,10,17,9], low6=1, high6=0, high7=0 and previous high digit9; the accepted shifted_no_dual_trap applies with both actual edges.","The generic original caller supplies only caps/base, actual Q5take5=[7,10,6,5,8] and Q11take3=[1,7,5]; width6 and all6 fresh cut witnesses are internal.","The original22 LowFifth witnesses, all6 new distinct cut witnesses and the SAME Good11 witness are retained.","The p9 consumer preserves all34 earlier witnesses; the8-arm invokes the generic profile using the SAME low_fifth history.","The historical API contains consumed rejected17/31/59 parent bodies. Their measured successor overlays are required for native admission; the new3 source bodies need no amendment."],execution:{source_invocations:0,accepted_replays:0},claim_about_P196:"OPEN"};
}
