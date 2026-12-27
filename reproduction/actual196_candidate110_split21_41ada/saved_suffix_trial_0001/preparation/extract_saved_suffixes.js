function extractSavedBadSuffixCorpus(twentyRaw,nativeSources,nativeLiterals,probe,prior){
 const wk=w=>JSON.stringify([w.pairs,w.center]),ek=e=>JSON.stringify([e.input.pairs,e.input.center,e.output.pairs,e.output.center]);
 function words(line){return [...line.matchAll(/⟨(\[[^\]]*\]), (none|some \d+)⟩/g)].map(m=>({pairs:JSON.parse(m[1]),center:m[2]==="none"?null:Number(m[2].slice(5))}));}
 const a=twentyRaw.indexOf("def recoveredNegativeWitnesses"),b=twentyRaw.indexOf("\ndef negativeWitness",a);
 if(a<0||b<a)throw Error("TwentyState block absent");const old=twentyRaw.slice(a,b).split("\n").filter(l=>l.trimStart().startsWith("⟨⟨[")).map(words);
 if(old.length!==183||old.some(r=>!r.length))throw Error("TwentyState row count");
 const expected=new Map(nativeLiterals.negatives.map(w=>[w.source_file+":"+w.definition,w])),chains=[];let aliases=0;
 for(const path of Object.keys(nativeSources).sort()){const f=nativeSources[path];if(!f.verified)throw Error("Unverified source");const file=path.split("/").at(-1);
  for(const line of f.raw.split("\n").filter(l=>/^def row\d+ : NegativeWitness :=/.test(l))){
   const name=/^def (row\d+)/.exec(line)[1],alias=/TwentyStateLowerBound\.certificate\.negative ⟨(\d+), by decide⟩/.exec(line);
   const chain=alias?old[Number(alias[1])]:words(line);if(alias)aliases++;
   const e=expected.get(file+":"+name);if(!e||!chain?.length||wk(e)!==wk(chain[0]))throw Error("Head/source disagreement "+file+":"+name);
   chains.push({kind:"EXISTING_CHECKED_CHAIN_LITERAL",source_file:file,source_git:f.pin.git_blob,definition:name,checked_theorem:"Agent104.DFASafety.NativeSamples."+file.slice(0,-5)+"."+name+"_checked",old_alias_index:alias?Number(alias[1]):null,words:chain});
  }
 }
 if(chains.length!==1491||aliases!==183)throw Error("Native row coverage");
 const currentNew=probe.records.filter(r=>r.outcome==="NEW_FINITE_BAD_CHAIN_FOUND");for(let i=0;i<currentNew.length;i++)chains.push({kind:"NEW_UNCOMPILED_CHAIN_LITERAL",source_git:"67988655cececb80e8b042419e9fb974af1e6169",definition:"rejects_"+String(i).padStart(3,"0"),words:currentNew[i].words});
 const negatives=new Map(prior.negatives.map(w=>[wk(w),w])),edges=new Map(prior.implications.map(e=>[ek(e),e])),newNegatives=[],newEdges=[];let suffixOccurrences=0,edgeOccurrences=0;
 for(const ch of chains){for(let i=0;i<ch.words.length;i++){suffixOccurrences++;const w=ch.words[i],provenance={kind:ch.kind,source_file:ch.source_file||null,source_git:ch.source_git,definition:ch.definition,position:i};
   if(!negatives.has(wk(w))){const x={...w,provenance};negatives.set(wk(w),x);newNegatives.push(x);}
   if(i+1<ch.words.length){edgeOccurrences++;const e={input:w,output:ch.words[i+1],provenance};if(!edges.has(ek(e))){edges.set(ek(e),e);newEdges.push(e);}}
  }}
 const positiveConflict=prior.positives.filter(w=>negatives.has(wk(w)));if(positiveConflict.length)throw Error("Existing positive appears in a bad-chain suffix");
 const corpus={states:null,state_count_policy:"inferred, no fixed upper bound",alphabet:19,terminalSlots:11,nodes:[{parent:-1,symbol:null}],positives:[],negatives:[],implications:[],globalBadPolicy:prior.globalBadPolicy},children=[{}];
 function insert(w){let node=0;for(const q of w.pairs){if(children[node][q]===undefined){children[node][q]=corpus.nodes.length;corpus.nodes.push({parent:node,symbol:q});children.push({});}node=children[node][q];}return{...w,node,slot:w.center===null?0:w.center/2+1};}
 corpus.positives=prior.positives.map(insert);corpus.negatives=[...negatives.values()].map(insert);corpus.implications=[...edges.values()].map(e=>({...e,input:insert(e.input),output:insert(e.output)}));
 return{corpus,extraction:{schema:"saved-bad-chain-suffix-extraction-v1",existing_chain_rows:1491,existing_twenty_aliases:183,new_uncompiled_chain_rows:currentNew.length,suffix_occurrences:suffixOccurrences,physical_edge_occurrences:edgeOccurrences,new_training_negative_words:newNegatives,new_training_physical_edges:newEdges,counts:{prior_negative_words:prior.negatives.length,prior_edges:prior.implications.length,added_negative_words:newNegatives.length,added_existing_or_preserved_edges:newEdges.length,total_negative_words:negatives.size,total_edges:edges.size,prefix_nodes:corpus.nodes.length},chains,source_status:"Existing chain literals reused as data; new22-chain source remains uncompiled. No old physical or negative theorem reproved.",stepWord_calls:0,old_proof_calls:0,old_candidate_calls:0}};
}