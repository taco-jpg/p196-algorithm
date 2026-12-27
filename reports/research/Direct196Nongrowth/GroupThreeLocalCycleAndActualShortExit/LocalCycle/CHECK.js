const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")(),checks=[];
function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
for(const[k,p]of Object.entries(input.pins))ck("complete raw input "+k,H.textPin(input[k]).git_blob===p.git_blob);
const s=input.source,f=input.fullSource,c=input.certificate;
for(const[k,v]of [["source",s],["fullSource",f],["audit",input.audit],["fullAudit",input.fullAudit]]){
 ck(k+" no trust escape",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b/.test(v.replace(/\/-[\s\S]*?-\//g,"")));
 ck(k+" autoImplicit disabled",v.includes("set_option autoImplicit false"));}
const names=["cycle_valid","periodic_step","seed_path_valid","seed_has_infinite_local_run","arbitrarily_long_seeded_run"],arities=[0,1,0,0,1],fnames=["full_lift_step","full_seed6_to_seed7","full_seed7_has_infinite_local_run","full_seed6_has_infinite_local_run"],farities=[4,0,0,0],types=[];
for(const[raw,audit,ns,as]of [[s,input.audit,names,arities],[f,input.fullAudit,fnames,farities]]){
 const examples=[...audit.matchAll(/\bexample\b([\s\S]*?)(?=:=)/g)].map(x=>x[1]);ck("full audit count "+ns[0],examples.length===ns.length);
 for(let i=0;i<ns.length;i++){const z=U.signature(raw,ns[i]);ck(ns[i]+" full binders",z.names.length===as[i]);ck(ns[i]+" exact imported type",T.compact(z.source_type)===T.compact(examples[i]));ck(ns[i]+" axiom print",audit.includes("#print axioms "+ns[i]));types.push({name:ns[i],arity:as[i],full_type:z.source_type});}}
function vector(name,raw){const m=new RegExp("def "+name+" : State := ([^\\n]+)").exec(raw);if(!m)throw Error(name);return [...m[1].matchAll(/\d+/g)].map(x=>Number(x[0]));}
const states=Array.from({length:6},(_,i)=>vector("cycle"+i,s)),seed=vector("seed",s);
ck("literal cycle",JSON.stringify(states)===JSON.stringify(c.cycle_states));ck("literal seed",JSON.stringify(seed)===JSON.stringify(c.seed_state));
const mid=s.slice(s.indexOf("def prefixMiddle :"),s.indexOf("\ntheorem seed_path_valid"));const middleNumbers=[...mid.slice(mid.indexOf(":=")+2).matchAll(/\d+/g)].map(x=>Number(x[0]));ck("all24 intermediate states",JSON.stringify(middleNumbers)===JSON.stringify(c.path_states.slice(1,-1).flat()));
function ports(v){return Array.from({length:v.length/3},(_,i)=>({q:v[3*i],l:v[3*i+1],b:v[3*i+2]}));}
function step(pv,qv,full=false){const p=ports(pv),q=ports(qv),rows=full?13:5,clocks=[1,0,0,0,1,0,0,0,0,1,1,1];for(let i=0;i<rows;i++){
 const a=p[i],b=q[i];for(const z of[a,b])if(!Number.isInteger(z.q)||z.q<0||z.q>18||![0,1].includes(z.l)||![0,1].includes(z.b))return false;
 if(b.q+a.l!==10*b.l+(b.q+a.l)%10||b.q+b.b!==10*a.b+(b.q+b.b)%10)return false;
 if(i===rows-1&&full)continue;
 const out=b.q+a.l-10*b.l,raw=clocks[i]===1?a.q+a.b:b.q+b.b,reflected=raw-10*Math.floor(raw/10);
 if(out+reflected!==(i===4&&!full?9:q[i+1].q))return false;}return true;}
states.forEach((v,i)=>ck("upper cycle equation "+i,step(v,states[(i+1)%6])));
c.path_states.slice(1).forEach((v,i)=>ck("upper prefix equation "+i,step(c.path_states[i],v)));
ck("period six",new Set(states.map(v=>v.join(","))).size===6);
const expected=["PortStep previous.x current.x","PortStep previous.w current.w","PortStep previous.v current.v","PortStep previous.s current.s","PortStep previous.m current.m","growingEmission previous.x current.x = current.w.q","nongrowingEmission previous.w current.w = current.v.q","nongrowingEmission previous.v current.v = current.s.q","nongrowingEmission previous.s current.s = current.m.q","growingEmission previous.m current.m = 9"];
for(const e of expected)ck("upper literal "+e,T.compact(s).includes(T.compact(e)));
ck("low recurrence",s.includes("current.lowNext = (current.q + previous.lowNext) / 10"));
ck("reflected recurrence",s.includes("previous.reflectedNext = (current.q + current.reflectedNext) / 10"));
ck("growing previous coefficient",s.includes("(previous.q + previous.reflectedNext) % 10"));
ck("nongrowing current coefficient",s.includes("(current.q + current.reflectedNext) % 10"));
const lowerNames=["k","j","c","b","f","a","e","d"];for(const n of lowerNames)ck("lower literal port "+n,f.includes("PortStep previous."+n+" current."+n));
for(let i=0;i<7;i++){const name=(i<4?"nongrowing":"growing")+"Emission previous."+lowerNames[i]+" current."+lowerNames[i]+" = current."+lowerNames[i+1]+".q";ck("lower literal emission "+i,f.includes(name));}
ck("M output bound to K9",f.includes("Step previous.upper current.upper ∧\n  current.k.q = 9 ∧ DownstreamStep previous current"));
function lower(name){const a=f.indexOf("def "+name+" (upper : State)"),b=f.indexOf("\ndef ",a+1);const body=f.slice(a,b);return [...body.slice(body.indexOf(":=")+2).matchAll(/\d+/g)].map(x=>Number(x[0]));}
const seven=lower("atSeven"),eight=lower("atEight"),steady=lower("steady");ck("lower eight-row states",[seven,eight,steady].every(v=>v.length===24));
const initial=f.slice(f.indexOf("def initialSix :"),f.indexOf("\ntheorem full_seed6_to_seed7"));const six=[...initial.slice(initial.indexOf(":=")+2).matchAll(/\d+/g)].map(x=>Number(x[0]));ck("complete initial13",six.length===39);
ck("initial upper retained row443",JSON.stringify(six.slice(0,15))===JSON.stringify(["X","W","V","S"].flatMap(n=>[input.upstreamSeed.six[n+"6"],input.upstreamSeed.six.low7[n],input.upstreamSeed.six.back7[n]]).concat([12,1,1])));
const fullPath=c.path_states.map((v,i)=>v.concat(i===0?seven:i===1?eight:steady));ck("initial6 to fullseed7",step(six,fullPath[0],true));
fullPath.slice(1).forEach((v,i)=>ck("full13 prefix equation "+i,step(fullPath[i],v,true)));
states.forEach((v,i)=>ck("full13 cycle equation "+i,step(v.concat(steady),states[(i+1)%6].concat(steady),true)));
ck("steady current18",steady.at(-3)===18);
ck("no actual orbit in full claim",!f.includes("orbit 196"));
ck("global closure qualification",s.includes("Finite widths, global reflected symmetry, centers")&&f.includes("No finite symmetric word"));
return {schema:"p196-group3-upper-and-full-nine-cycle-author-review-v1",status:"SOURCE_ONLY_AUTHOR_DATA_PASS_NATIVE_PENDING",passed:checks.length,checks,full_types:types,source_pins:input.pins,certificate:{seed:c.seed_trace,prefix_edges:c.path_states.length-1,cycle_edges:states.length,full_rows:13,initial_six:six,lower7:seven,lower8:eight,steady_lower:steady},findings:["Reachable six-state K-nine cycle; the whole graph remains bounded/partial.","All25 retained prefix edges and six cycle edges satisfy all five rows.","Eight downstream rows extend the run through a two-step transient, then constant K/J/C/B/F9 and A/E/D18.","All13-row bounds and both carry recurrences pass on the finite certificate; the lift proof is uniform in the upper states.","Lean source uses ordinary kernel decide on fixed certificates and induction.","This is not a finite symmetric word, actual196 orbit or P196 return cycle.","All nine imported endpoint types match literally after whitespace normalization.","Native compile, official replay and imported audits remain pending."],native:0,admission:false};