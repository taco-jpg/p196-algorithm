function extractCandidateAndTables(candidateSource, tableSource, twentyDataSource, twentyOneCertificate){
 function required(re,s,label){const m=re.exec(s);if(!m)throw Error(label);return m[1];}
 const transitions=JSON.parse(required(/def transitions[^=]*:=\s*(\[[\s\S]*?\])\s*\n\s*def terminals/,candidateSource,"transitions"));
 const terminals=JSON.parse(required(/def terminals[^=]*:=\s*(\[[\s\S]*?\])\s*\n\s*\/--/,candidateSource,"terminals"));
 if(transitions.length!==20||transitions.some(r=>r.length!==19||r.some(n=>!Number.isInteger(n)||n<0||n>=20))||terminals.length!==20||terminals.some(r=>r.length!==11||r.some(n=>typeof n!=="boolean")))throw Error("model dimensions");
 const states=[];for(const m of tableSource.matchAll(/def state(\d+) : State := ⟨(\d+), (\d+), (\d+), \(?(-?\d+)\)?, (true|false)⟩/g)){states[+m[1]]={overflow:+m[2],low:+m[3],high:+m[4],delay:+m[5],started:m[6]==="true"};}
 const edges=[],terminalRows=[];
 function opt(s){return s==="none"?null:+s.match(/\d+/)[0];}
 for(const block of tableSource.matchAll(/def edges(\d+) : List Edge := \[([\s\S]*?)\n\]/g)){
   for(const m of block[2].matchAll(/⟨state(\d+), (\d+), (\d+), state(\d+)⟩/g))edges.push({source:+m[1],input:+m[2],output:+m[3],target:+m[4]});
 }
 for(const block of tableSource.matchAll(/def terminals(\d+) : List TerminalRow := \[([\s\S]*?)\n\]/g)){
   for(const m of block[2].matchAll(/⟨state(\d+), (none|\(some \d+\)), (none|\(some \d+\)), (none|\(some \d+\))⟩/g))terminalRows.push({source:+m[1],center:opt(m[2]),extra:opt(m[3]),outputCenter:opt(m[4])});
 }
 if(states.length!==46||edges.length===0||terminalRows.length===0)throw Error("table dimensions");
 const oldNegativeHeads=[];
 for(const m of twentyDataSource.matchAll(/-- Negative witness (\d+);[^\n]*\n\s*⟨⟨(\[[^\]]*\]), (none|some \d+)⟩/g))oldNegativeHeads.push({provenance:"twenty",index:+m[1],pairs:JSON.parse(m[2]),center:opt(m[3])});
 for(const n of twentyOneCertificate.negative_witnesses)oldNegativeHeads.push({provenance:"twentyone",index:n.index,pairs:n.fold[0],center:n.fold[1]===null?null:n.fold[1]*2});
 const allOldWords=[];
 for(const m of twentyDataSource.matchAll(/⟨(\[[^\]]*\]), (none|some \d+)⟩/g))allOldWords.push({pairs:JSON.parse(m[1]),center:opt(m[2])});
 return {transitions,terminals,states,edges,terminalRows,oldNegativeHeads,allOldWords,
  extraction:"Literal source data only; no subject code evaluation and no old predicate replay."};
}
