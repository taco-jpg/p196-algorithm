// Produce exact original MultiwallCutMacro.Valid sources for two genuine births.
const {affineEngine}=require("../affine-run-existence-20261231/affine_run_checker.js");
const data={"P0":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9],"W0":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"Wr":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6],"Wc":[12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10],"A139":[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4],"M139":[14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4],"S139":[2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11],"P1":[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9],"W1":[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17],"W1r":[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16],"NA0":[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14],"NB0":[4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16],"NC0":[16,7,17,17,7,1,4,15,9,15,18,18,6,5,2,14,9,12,12,14,12,14,10,4,6,0,4,18,6,7,18,2,4,6,11,14,16,18,18,6,15,7,7,15,12,12,4,6,4,6,6,7,4],"ND0":[14],"NA2":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12],"NB2":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"NC2":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]};
function fixedCutCertificate(E,data,mode,r){
 const build=bases=>{
   const runs=[];const fix=q=>E.append(runs,q,[1n,0n,0n,0n]);const stock=(q,c,i=-1)=>E.append(runs,q,[BigInt(c),...Array.from({length:3},(_,j)=>i===j?1n:0n)]);
   data.P0.forEach(fix);stock(9,bases[0],0);data.W0.forEach(fix);stock(18,mode==="H"?r:bases[2],mode==="H"?-1:2);data.Wr.forEach(fix);stock(9,bases[1],1);data.Wc.forEach(fix);stock(0,mode==="Z"?r:bases[2],mode==="Z"?-1:2);return {runs,center:null};
 };
 const expected=mode==="H"?[18,18,0]:[9,0,18];
 const collect=bases=>{
   let row=build(bases),rows=[];
   for(let t=0;t<=200;t++){
     let raw=[],stocks=[],offset=0;
     for(const [q,l] of row.runs){const n=Number(l[0]),i=l.slice(1).findIndex(v=>v!==0n);if(i>=0){if(stocks[i])throw Error("parameter split");stocks[i]={q,start:offset,end:offset+n};}
       for(let j=0;j<n;j++)raw.push(q);offset+=n;}
     const full=raw.concat(row.center===null?[]:[2*row.center],raw.slice().reverse());
     const carry=[0],digit=[];for(const q of full){const x=q+carry.at(-1);digit.push(x%10);carry.push(Math.floor(x/10));}
     const g=carry.at(-1);if(g)digit.push(g);
     const ports=Array.from({length:raw.length+1},(_,i)=>({lo:carry[i],hi:carry[full.length-i],delay:g?digit[full.length-i]:-1,started:i>0}));
     rows.push({raw,center:row.center,stocks,ports,g});
     if(expected.every((q,i)=>stocks[i].q===q))return rows;
     const z=E.advance(row);if(!z.safe)throw Error("unsafe");row=z.row;
   }
   throw Error("birth timeout");
 };
 const em=(p,q,i)=>p.g?(q+p.ports[i].lo)%10+p.ports[i].delay:(q+p.ports[i].lo)%10+(q+p.ports[i+1].hi)%10;
 const self=(p,q,i)=>{
   const s=p.ports[i],v=p.raw[i];return s.started&&s.hi===Math.floor((v+s.hi)/10)&&s.lo===Math.floor((v+s.lo)/10)&&(!p.g||s.delay===(v+s.hi)%10)&&em(p,v,i)===q.raw[i];
 };
 let bases,rows,cuts;
 for(let pad=0;pad<=256;pad+=8){
   bases=[15+pad,15+pad,(mode==="H"?23:45)+pad];
   try{rows=collect(bases);}catch(err){continue;}
   cuts=[];
   for(let j=0;j<3;j++){
     const lo=Math.max(...rows.map(p=>p.stocks[j].start),1);
     const hi=Math.min(...rows.map(p=>p.stocks[j].end));
     let found=-1;
     for(let i=lo;i<hi;i++)if(rows.slice(0,-1).every((p,t)=>self(p,rows[t+1],i))){found=i;break;}
     if(found<0)break;cuts.push(found);
   }
   if(cuts.length===3)break;
 }
 if(cuts.length!==3)throw Error("no common cuts");
 // Physical and original Valid conditions, not a Lean invocation.
 let checks=0;const req=(b,msg)=>{checks++;if(!b)throw Error(msg);};
 const enc=a=>a.map(q=>String.fromCharCode(48+q)).join("");
 for(let t=0;t<rows.length;t++){
   const p=rows[t];req(p.raw.slice(0,cuts[0]).some(q=>q>9&&q!==11),"safe prefix");
   req(p.g===0||p.g===1,"overflow");
   if(t===rows.length-1)break;
   const q=rows[t+1];req(p.raw[0]>0,"head");req(p.ports[0].lo===0&&p.ports[0].hi===p.g,"initial carry");
   for(let i=0;i<p.raw.length;i++){
     const a=p.raw[i],s=p.ports[i],z=p.ports[i+1];
     req(a>=0&&a<=18&&z.hi<=1&&z.lo===Math.floor((a+s.lo)/10)&&s.hi===Math.floor((a+z.hi)/10),"transition");
     req(!p.g||z.delay===(a+z.hi)%10,"delay");
     req(em(p,a,i)===q.raw[i],"emit");
   }
   for(const i of cuts)req(self(p,q,i),"loop");
   const end=p.ports.at(-1);
   req(p.center===null?end.lo===end.hi:Math.floor((2*p.center+end.lo)/10)===end.hi,"terminal");
   const c=p.g?(p.center===null?end.delay:null):(p.center===null?null:(2*p.center+end.lo)%10);
   req(c===q.center,"actual center");
   const extra=p.g&&p.center!==null?[(2*p.center+end.lo)%10+end.delay]:[];
   req(String(q.raw.slice(p.raw.length))===String(extra),"terminal extra");
 }
 const phases=rows.map(p=>({raw:enc(p.raw),center:p.center===null?null:2*p.center,ports:enc(p.ports.map(s=>20*s.lo+10*s.hi+(p.g?s.delay:0))),g:p.g}));
 // Independent direct integer validation at three distinct parameter triples.
 let integerChecks=0;
 for(const vals of [[0,0,0],[2,5,1],[4,0,7]]){
   const nums=build(bases);const x=vals.map(BigInt);let n=E.realize(nums,x);
   for(let t=0;t<rows.length;t++){
     const p=rows[t],actual=E.fold(n);
     const target=[];for(let i=0;i<p.raw.length;i++){const j=cuts.indexOf(i);if(j>=0)for(let a=0;a<vals[j];a++)target.push(p.raw[i]);target.push(p.raw[i]);}
     req(actual.center===p.center&&String(actual.q)===String(target),"direct original integer mismatch");
     if(t>0)req(actual.safe,"direct palindrome");integerChecks++;
     if(t+1<rows.length)n+=BigInt(String(n).split("").reverse().join(""));
   }
 }
 return {mode,r,bases,cuts,steps:rows.length-1,checks,integerChecks,phases};
}
function leanSource(c){
 const ns=c.mode==="H"?"HighFirst13":"ZeroFirst7",T=c.steps;
 const phases=c.phases.map(p=>`⟨${JSON.stringify(p.raw)},${p.center===null?"none":"some "+p.center},${JSON.stringify(p.ports)},${p.g}⟩`).join(",\n");
 const ordered=[...c.cuts].sort((a,b)=>a-b); const cuts=ordered.join(",");
 let s=`import MultiwallCutMacro\nimport MultiwallVariableRecharge\n\n/-! SOURCE_ONLY / NOT COMPILED. Generated physical carry certificates.\nAll phase centers use the original doubled middle digit convention.\nIndependent arithmetic replay is documented in README.md. -/\nnamespace Fusion196.AsyncTimer.${ns}\nopen Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily\nopen Fusion196.MultiwallRecharge (Phase)\nopen Fusion196.MultiwallCutMacro\nopen Fusion196.MultiwallVariableRecharge (SafePath SafeWord of_family)\nset_option autoImplicit false\nset_option warningAsError true\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\ndef phases : List Phase := [\n${phases}\n]\ndef phase (t : Nat) : Phase := phases.getD t ⟨\"\",none,\"\",0⟩\ndef cuts : List Nat := [${cuts}]\ndef param (u v w i : Nat) : Nat := if i=${c.cuts[0]} then u else if i=${c.cuts[1]} then v else if i=${c.cuts[2]} then w else 0\ndef row (t u v w : Nat) : Word := word (phase t) (param u v w) cuts\n\ndef Edge (t : Nat) : Prop := Valid (phase t) (phase (t+1)) cuts\ninstance (t : Nat) : Decidable (Edge t) := by unfold Edge; infer_instance\n`;
 for(let i=0;i<T;i++)s+=`theorem edge_${i} : Edge ${i} := by decide +kernel\n`;
 s+=`\ntheorem finite_edge (t : Nat) (ht : t < ${T}) : Edge t := by\n`;
 for(let i=0;i<T;i++)s+=`  by_cases h${i}:t=${i}\n  · rw [h${i}]; exact edge_${i}\n`;
 s+=`  omega\n\ntheorem step_at (t u v w : Nat) (ht : t < ${T}) : CompleteStep (row t u v w) (row (t+1) u v w) :=\n  step_of_valid _ _ _ _ (finite_edge t ht)\n\ndef SafePre (t : Nat) : Prop := (segment (phase t) 0 ${c.cuts[0]}).any (fun q=>decide (9<q ∧ q≠11))=true\ninstance (t : Nat) : Decidable (SafePre t) := by unfold SafePre; infer_instance\n`;
 for(let i=0;i<=T;i++)s+=`theorem pre_${i} : SafePre ${i} := by decide +kernel\n`;
 s+=`\ntheorem finite_safe (t : Nat) (ht : t ≤ ${T}) : SafePre t := by\n`;
 for(let i=0;i<=T;i++)s+=`  by_cases h${i}:t=${i}\n  · rw [h${i}]; exact pre_${i}\n`;
 s+=`  omega\n\ntheorem safe_at (t u v w : Nat) (ht : t ≤ ${T}) : SafeWord (row t u v w) := by\n  obtain ⟨q,hq,hv⟩:=List.any_eq_true.mp (finite_safe t ht)\n  have he : 9<q ∧ q≠11 := of_decide_eq_true hv\n  refine ⟨q,?_,he⟩\n  change q ∈ segment (phase t) 0 ${c.cuts[0]} ++ List.replicate (param u v w ${c.cuts[0]}) (qAt (phase t) ${c.cuts[0]}) ++ stretch (phase t) ${c.cuts[0]} (param u v w) [${ordered[1]},${ordered[2]}]\n  simp only [List.mem_append]\n  exact Or.inl (Or.inl hq)\n\ntheorem birth_path (u v w : Nat) : SafePath ${T} (row 0 u v w) (row ${T} u v w) :=\n  of_family (fun t=>row t u v w) ${T} (fun t ht=>step_at t u v w ht) (fun t ht=>safe_at t u v w ht)\n\n#print axioms birth_path\nend Fusion196.AsyncTimer.${ns}\n`;
 return s;
}
const fs=require("node:fs");for(const [m,r] of [["H",13],["Z",7]]){const c=fixedCutCertificate(affineEngine(),data,m,r);fs.writeFileSync(m==="H"?"HighFirst13.lean":"ZeroFirst7.lean",leanSource(c));const {phases,...stats}=c;console.log(stats);}
