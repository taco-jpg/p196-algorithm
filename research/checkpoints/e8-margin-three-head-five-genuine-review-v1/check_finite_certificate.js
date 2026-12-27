function auditFiniteCertificate(){
const ck=eval("("+load(N+"check_source")+")"),eq=eval("("+load(N+"json_source")+")"),api=load(N+"api");
const f=JSON.parse(load(N+"body_73f238bb9a8211f6c0d3c293814db3e5e160109a")),layerDecl=api.sources[0].declarations.find(x=>x.name==="layer").definition;
const sections=[...layerDecl.matchAll(/\|\s*(\d+)\s*=>\s*([\s\S]*?)(?=\n\s*\||$)/g)],layers=[];
for(const a of sections){const i=+a[1],tuples=[...a[2].matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)].map(x=>x.slice(1).map(Number));layers[i]=tuples;}
ck("finite:literal-layer-count",layers.length===8,{count:layers.length});
ck("finite:layer-count-vector",eq(layers.map(x=>x.length),[18,18,22,24,34,35,62,65]),{counts:layers.map(x=>x.length)});
for(let i=0;i<8;i++){ck("finite:literal-layer:"+i,eq(layers[i],f.layers[i]),{literal_entries:layers[i].length});ck("finite:unique-bounded-layer:"+i,new Set(layers[i].map(x=>x.join(","))).size===layers[i].length&&layers[i].every(x=>x.length===4&&x.every(n=>Number.isInteger(n)&&n>=0&&n<=18)),{entries:layers[i].length,coefficient_bounds:[0,18]});}
function ports(u,p,t){let l=[u%2];for(let j=0;j<3;j++)l.push(Math.floor((p[j]+l[j])/10));let h=Array(4);h[3]=Math.floor((p[3]+t)/10);for(let j=2;j>=0;j--)h[j]=Math.floor((p[j]+h[j+1])/10);return {l,h};}
function advance(u,p,t){const {l,h}=ports(u,p,t);return p.map((a,j)=>(a+l[j])%10+(u%2===0?((j?p[j-1]:0)+h[j])%10:(a+(j<3?h[j+1]:t))%10));}
function permitted(u,p,t){const q=ports(u,p,t).h,a=p[0];if(u===9)return(a<=3&&q[1]===0)||(a>=4&&a<=7&&q[1]===1);if(u===11)return((a===1||a===3)&&q[1]===0)||((a===5||a===7)&&q[1]===1);if(u===13)return(a===3&&q[1]===0)||(a===7&&q[1]===1);if(u===15)return a===7&&q[1]===1&&((p[1]===12&&q[2]===1)||(p[1]===17&&q[2]===0));return true;}
const expectedKeys=[];for(let i=0;i<7;i++)for(const p of layers[i])for(const t of [0,1])expectedKeys.push([i,p.join(","),t].join("|"));
const recordedKeys=f.checks.map(r=>[r.i,r.p.join(","),r.t].join("|"));
ck("finite:complete-listed-transition-domain",f.checks.length===426&&new Set(recordedKeys).size===426&&eq([...expectedKeys].sort(),[...recordedKeys].sort()),{rows:f.checks.length,definition:"Each frozen incoming layer row with both binary continuation carries; no new reachability search."});
let admissible=0;for(const [j,r] of f.checks.entries()){const good=permitted(8+r.i,r.p,r.t),next=advance(8+r.i,r.p,r.t),covered=layers[r.i+1].some(q=>eq(q,next));if(good)admissible++;ck("finite:listed-transition:"+j,r.good===good&&eq(r.next,next)&&r.pass===true&&(!good||covered),{phase:8+r.i,prefix:r.p,continuation:r.t,permitted:good,next,covered});}
const terminalKeys=f.terminal.map(r=>r.p.join(",")+"|"+r.t),expectedTerminal=layers[7].flatMap(p=>[0,1].map(t=>p.join(",")+"|"+t));
ck("finite:complete-listed-terminal-domain",f.terminal.length===130&&new Set(terminalKeys).size===130&&eq(terminalKeys.sort(),expectedTerminal.sort()),{rows:130});
const permittedTerminal=[];for(const [j,r] of f.terminal.entries()){const good=permitted(15,r.p,r.t),conclusion=r.p[0]===7&&r.p[1]===12&&r.p[2]===9;ck("finite:listed-terminal:"+j,r.good===good&&r.pass===true&&(!good||conclusion),{prefix:r.p,continuation:r.t,permitted:good,required_first_three:[7,12,9]});if(good)permittedTerminal.push({prefix:r.p,continuation:r.t});}
const seedPairs=[];for(const d of [1,4,5,8])for(let x=2;x<=10-d;x++)seedPairs.push({d,x,prefix:[5,2*x,2*(d+x-2),18]});
ck("finite:complete-eighteen-seed-classes",seedPairs.length===18&&new Set(seedPairs.map(x=>x.prefix.join(","))).size===18&&eq(seedPairs.map(x=>x.prefix.join(",")).sort(),layers[0].map(x=>x.join(",")).sort()),{classes:seedPairs});
ck("finite:ordinary-decide-only",Array.from({length:7},(_,i)=>api.sources[0].declarations.find(x=>x.name==="layer_step_"+i).definition).every(t=>/by\s+decide\s*$/.test(t))&&/by\s+decide\s*$/.test(api.sources[0].declarations.find(x=>x.name==="terminal_checked").definition),{transition_certificates:7,terminal_certificates:1,native_decide:false});
const result={schema:"p196.head-five-independent-frozen-finite-certificate-audit.v1",source:api.sources[0].source,certificate:"73f238bb9a8211f6c0d3c293814db3e5e160109a",counts:layers.map(x=>x.length),transition_cases:426,admissible_transition_cases:admissible,terminal_cases:130,permitted_terminal_cases:permittedTerminal,seed_classes:seedPairs,scope:"Independent arithmetic evaluation of the already supplied finite certificate rows and literal Lean tables only. No graph census or reachability search; no execution or claim of Lean verification."};store(N+"finite_audit",result);return result;
}
