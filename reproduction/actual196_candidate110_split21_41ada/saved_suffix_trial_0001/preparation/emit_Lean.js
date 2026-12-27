function emitNewConcreteLean(template,candidate,corpus,witness,name){
 const N=candidate.transitions.length,raw=Array.from({length:N},()=>[false,false,false,true]);raw[0][0]=true;
 function reach(first,alphabet,m){const q=[],seen=new Set();for(const x of first){const a=candidate.transitions[0][x];if(!seen.has(a)){seen.add(a);q.push(a);}}for(let i=0;i<q.length;i++){const a=q[i];raw[a][m]=true;for(const x of alphabet){const b=candidate.transitions[a][x];if(!seen.has(b)){seen.add(b);q.push(b);}}}}
 reach([1,2,3,4,5,6,7,8,9],[0,1,2,3,4,5,6,7,8,9],1);reach([11],[0,11],2);
 const word=w=>"⟨["+w.pairs.join(", ")+"], "+(w.center===null?"none":"some "+w.center)+"⟩";
 const mat=rows=>rows.map(r=>"  ["+r.join(", ")+"]").join(",\n"),ws=x=>x.map(w=>"  "+word(w)).join(",\n"),es=x=>x.map(e=>"  ("+word(e.input)+", "+word(e.output)+")").join(",\n");
 let out=template.replaceAll("Candidate110Concrete21Checkpoint",name).replaceAll("Fin 21","Fin "+N).replaceAll("BooleanDFA 21","BooleanDFA "+N).replaceAll("DFA 21","DFA "+N).replace("A concrete 21-state","A concrete "+N+"-state");
 function list(name,value){const m="def "+name+" :",start=out.indexOf(m),a=out.indexOf(":= [\n",start)+5,b=out.indexOf("\n]\n\n",a);if(start<0||a<5||b<a)throw Error("exact list selector "+name);out=out.slice(0,a)+value+out.slice(b);}
 list("transitions",mat(candidate.transitions));list("terminals",mat(candidate.terminals));list("safetyTable",mat(raw));list("positiveSamples",ws(corpus.positives));list("negativeSamples",ws(corpus.negatives));list("finiteEdges",es(corpus.implications));list("newPhysicalEdges",es([witness]));
 out=out.replace("positiveSamples.length = 20","positiveSamples.length = "+corpus.positives.length).replace("negativeSamples.length = 229","negativeSamples.length = "+corpus.negatives.length).replace("finiteEdges.length = 52","finiteEdges.length = "+corpus.implications.length);
 out=out.replace("/-- Only the 83 physical edges absent from the retained 877-edge catalog. -/","/-- One physical witness absent from the durable retained edge catalog. -/");
 out=out.replace("def closureInput : Word := ⟨[1, 15], some 0⟩","def closureInput : Word := "+word(witness.input)).replace("def closureOutput : Word := ⟨[3, 10], some 2⟩","def closureOutput : Word := "+word(witness.output));
 if(/\bsorry\b|\badmit\b|^\s*axiom\s/m.test(out))throw Error("forbidden proof placeholder");
 return{lean:out,safety_rows:raw,state_count:N,status:"UNCOMPILED_NEW_CONCRETE_CANDIDATE"};
}