function peer(I,H){
const checks=[];const C=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
const A=I.api.value,P=I.projection.value,S=I.source.text;
for(const[k,v]of Object.entries(I.sources))C("whole "+k,same(H.pin(v.text),v.pin));
for(const[k,v]of [["API",I.api],["projection",I.projection],["carry peer",I.carry_peer],...I.providers.map((p,i)=>["provider"+i,p])])C(k,same(H.pin(v.text),v.pin));
const byPin=new Map(Object.values(I.sources).map(s=>[s.pin.git_blob,s])),prior=new Map(I.providers.flatMap(p=>[...p.value.own,...p.value.called]).map(r=>[r.qualified_name,r]));
for(const[section,rs]of[["own",A.own],["called",A.called]])for(const r of rs){
const s=byPin.get(r.source.git_blob),i=s?.text.indexOf(r.full);C(section+" source "+r.name,!!s&&same(s.pin,r.source));
C(section+" span "+r.name,i>=0&&H.utf8(s.text.slice(0,i)).length===r.start_byte&&r.end_byte-r.start_byte===H.utf8(r.full).length);
C(section+" assembly "+r.name,r.type+r.separator+r.body===r.full);
for(const k of["full","type","body"])C(section+" "+k+" "+r.name,same(H.pin(r[k]),r[k+"_pin"]));
if(section==="called"){const p=prior.get(r.qualified_name);C("exact prior "+r.name,!!p&&p.full===r.full&&p.type===r.type&&p.body===r.body&&same(p.source,r.source));}}
C("8 own 10 called",A.own.length===8&&A.called.length===10);
C("imports",JSON.stringify(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]))===JSON.stringify(["P196.W20ScalarT240.Terminal22Selected16Phase53FourGuardPartition","P196.W20ScalarT240.Terminal22Selected16Phase53ActualCarryGuards"]));
C("six prints",JSON.stringify(Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]))===JSON.stringify(["context_counts","context_cover_checked","context_inlet_checked","context_inlet_eq","contextRows_spec","caps_retained_context"]));
C("no holes",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(S.replace(/^#print axioms .+$/gm,"")));
const get=n=>A.own.find(r=>r.name===n),ret=A.called.find(r=>r.name==="retained53"),rows=JSON.parse(ret.body.trim()),counts={},rejected=[];
C("keys",get("contextKeys").body.trim()==="[(4,1),(5,0),(5,1),(7,0)]");
C("group",get("contextRows").body.trim()==="retained53.filter (fun q => decide (q.getD 2 0=z ∧ depth3Of5 q 1=u))");
C("97 and194",rows.length===97&&P.rows===97&&P.checks.length===194);
C("saved source",same(P.source,I.source.pin)&&same(P.input,ret.source));
rows.forEach((q,i)=>{const x=P.checks[2*i],y=P.checks[2*i+1];
C("exact literal pair "+i,q.length===5&&q.every(n=>Number.isInteger(n)&&0<=n&&n<=18)&&JSON.stringify(x.prefix)===JSON.stringify(q)&&JSON.stringify(y.prefix)===JSON.stringify(q)&&x.inlet===0&&y.inlet===1);
C("saved comparison "+i,x.canonical===y.canonical&&(x.canonical===0||x.canonical===1)&&x.holds===true&&y.holds===true);
const k=q[2]+","+x.canonical;counts[k]=(counts[k]??0)+1;for(const r of[x,y])if(!r.admissible)rejected.push(r);});
C("counts",JSON.stringify(counts)===JSON.stringify({"4,1":21,"5,0":23,"5,1":18,"7,0":35})&&JSON.stringify(counts)===JSON.stringify(P.counts));
C("only rejected boundary",rejected.length===1&&JSON.stringify(rejected[0].prefix)==="[12,10,4,9,9]"&&rejected[0].inlet===0);
C("sole critical literal",JSON.stringify(rows.filter(q=>q[3]===9&&q[4]===9))==="[[12,10,4,9,9]]");
C("bounded guard premise",get("context_inlet_eq").type.includes("(hc : c≤1)")&&get("context_inlet_eq").type.includes("(hg : sourceInlet53B q c=true)"));
C("conditional finite implication",get("context_inlet_checked").type.includes("sourceInlet53B q c=true → depth3Of5 q c=depth3Of5 q 1"));
C("actual width5",get("caps_retained_context").type.includes("(hw5 : 5≤width)"));
C("actual edge bit",get("caps_retained_context").body.includes("exact he5.1.1.2"));
C("same guard",get("caps_retained_context").body.includes("caps_sourceInlet53B width rows hc b hb hw5"));
C("same carry",get("caps_retained_context").body.includes("(highCarry (b+53) (rows.getD (b+53) []) 5) hc5 hg"));
C("equality orientation",get("caps_retained_context").body.includes("exact hactual.symm.trans hfixed"));
C("carry prior closed",I.carry_peer.value.source.git_blob==="54a0d2fcde031876937696a7524349d4eb8a1d3b"&&I.carry_peer.value.status==="CLOSED_SOURCE_MATH_API_NATIVE_PENDING");
return{schema:"p196-phase53-initial-context-independent-v1",status:"CLOSED_SOURCE_MATH_API_NATIVE_PENDING",checks,passed:checks.length,failed:[],counts,whole_sources:Object.keys(I.sources).length,own:8,called:10,prints:6,saved_inlet_records:194,reviewer_sourceInlet_evaluations:0,reviewer_depth3Of5_evaluations:0,physical_predicate_calls:0,trajectory_queries:0,native_calls:0};}
