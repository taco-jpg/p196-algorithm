function inspectFourCutSource(){
const H=eval(load("rootHashModuleCode")+";({describe})"),src=load("N5LEAN:authored").lean,w=load("N5AUDIT:json:summary06").witness,prior=load("N5AUDIT:auditResult"),rows=[];
const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
const same=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const check=(name,pass,evidence)=>{const x={name,status:pass?"PASS":"FAIL",evidence};rows.push(x);store("N5LEAN:authorCheck:"+rows.length,x);};
const eq=(n,a,b)=>check(n,same(a,b),{actual:a,expected:b});
const words=x=>[...x.matchAll(/⟨\[([0-9, ]*)\], (none|some ([0-9]+))⟩/g)].map(m=>({pairs:m[1].trim()?m[1].split(",").map(z=>Number(z.trim())):[],center:m[2]==="none"?null:Number(m[3])}));
const part=(a,b)=>src.slice(src.indexOf(a),src.indexOf(b));
eq("source.sole_import",src.split("\n").filter(x=>x.startsWith("import ")),["import P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001"]);
eq("source.accepted_words",words(part("def acceptedWord","def incomingWord")),w.aliasLinks.map(x=>x.acceptedWord));
eq("source.incoming_words",words(part("def incomingWord","def segmentStart")),w.aliasLinks.map(x=>x.physicalInput));
const segmentBlock=part("def segmentTail","def negativeTail");
const lists=[...segmentBlock.matchAll(/  \| (0|1|2|_) => \[([\s\S]*?)\n    \]/g)].map(x=>({branch:x[1],words:words(x[2])}));
const starts=[90,106,120,133],ends=[106,120,133,138];
eq("source.segment_lengths",lists.map(x=>x.words.length),[16,14,13,5]);
for(let i=0;i<4;i++){
 eq("source.segment_exact_outputs."+i,lists[i].words,w.chain.slice(starts[i],ends[i]).map(x=>x.output));
 eq("source.segment_end_is_cut_side."+i,lists[i].words.at(-1),w.aliasLinks[i].acceptedWord);
}
eq("source.negative_tail",words(part("def negativeTail","/-- Exactly")),w.chain.slice(138).map(x=>x.output));
check("source.inherited_root_alias",src.includes("def rootWord : Word := Current398SixCollisionObstruction0001.rootWord"),{root:w.rootWord,seed_origin_claim:false});
check("source.inherited_prefix_start",src.includes("| 0 => Current398SixCollisionObstruction0001.acceptedWord 0"),{adopted_prefix:prior.reuse.exact_prefix_edges});
eq("source.new_first_input_matches_inherited_endpoint",w.chain[90].input,prior.reuse.old_prefix_endpoint);
for(let i=1;i<4;i++)check("source.segment_start_alias."+i,src.includes("| "+(i===3?"_":i)+" => incomingWord "+(i-1)),{segment:i,source_cut:i-1});
eq("source.new_physical_data_count",lists.reduce((z,x)=>z+x.words.length,0)+4,52);
const headings=[...src.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
eq("source.declaration_inventory",headings,["rootWord","acceptedWord","incomingWord","segmentStart","segmentTail","negativeTail","forward_segments_checked","splice_layout_checked","negative_chain_checked","root_word_requires_acceptance_cut","root_word_requires_state_separation"]);
const endpoints=["forward_segments_checked","splice_layout_checked","negative_chain_checked","root_word_requires_acceptance_cut","root_word_requires_state_separation"];
eq("source.printed_endpoint_order",[...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),endpoints);
check("source.no_unproved_axioms_or_unsafe_commands",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src),{new_axiom_declarations:0});
const currentInstance=load("N5LEAN:json:FinalCut_repair_API").source_delta.local_instance;
check("source.existing_constructive_acceptance_instance",src.includes(currentInstance),{supplier:load("N5LEAN:pin:FinalCut_source"),new_global_or_classical_instance:false});
for(const name of ["root_word_requires_acceptance_cut","root_word_requires_state_separation"]){
 const off=src.indexOf("theorem "+name),end=src.indexOf(" := by",off),statement=src.slice(off,end);
 check("source.explicit_premises."+name,statement.includes("(hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord)")&&statement.includes("∃ i : Fin 4"),{statement});
}
for(const name of ["forwardChain_accepted","badChain_rejected","common_suffix_distinguishes"])check("source.Core_API."+name,src.includes(name)&&load("N5AUDIT:raw:Core_source").includes("theorem "+name),{existing_supplier:load("N5AUDIT:pin:Core_source")});
for(const name of ["forward_segments_checked","splice_layout_checked"])check("source.Six_public_API."+name,src.includes("Current398SixCollisionObstruction0001."+name)&&load("N5AUDIT:raw:Six_source").includes("theorem "+name),{accepted_supplier:load("N5AUDIT:pin:Six_source")});
const old=load("N5LEAN:raw:LengthFive_source"),negativeInput=words(old.slice(old.indexOf("def negativeInput"),old.indexOf("def negativeTail")))[0],negativeWords=words(old.slice(old.indexOf("def negativeTail"),old.indexOf("theorem negative_chain_checked")));
let previous=negativeInput;const oldEdges=negativeWords.map(output=>{const x={input:previous,output};previous=output;return x;});
const oldKeys=new Set(oldEdges.map(x=>JSON.stringify([x.input,x.output]))),newEdges=w.chain.slice(90).map(x=>({input:x.input,output:x.output})),overlap=newEdges.map((x,i)=>({index:i+90,present:oldKeys.has(JSON.stringify([x.input,x.output]))})).filter(x=>x.present);
eq("reuse.LengthFive_six_tail_dedup",overlap,[]);
const full=load("N5LEAN:json:Six_FULL"),provider=load("N5LEAN:tool:Six_FULL").structuredContent;
eq("reuse.Six_Root_raw_Git",provider.sha,load("N5LEAN:pin:Six_FULL").git_blob);
eq("reuse.Six_Root_status",full.status,"FULL");
eq("reuse.Six_Root_source_identity",{bytes:full.source_bytes,sha256:full.source_sha256,git_blob:full.source_git_blob},load("N5AUDIT:pin:Six_source"));
eq("reuse.Six_Root_module",full.module,"P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001");
eq("reuse.Six_Root_closure",[full.accepted_imports,full.total_closure],[15,16]);
eq("reuse.Six_object_metadata",{bytes:full.object_bytes,sha256:full.object_sha256,git_blob:full.object_git_blob},{bytes:1977096,sha256:"f89aa1048bc80c2d794b8b6c14f9684e3e265173909bf48448e53558892a4be6",git_blob:"618cc8993fa0817e70cb2f290f702adb41c451ea"});
const lengthFacts=w.aliasLinks.map((x,i)=>({index:i,accepted_length:x.acceptedWord.pairs.length,incoming_length:x.physicalInput.pairs.length,center:x.commonCenter}));
eq("coordinate.exact_pair_lengths",lengthFacts.map(x=>[x.accepted_length,x.incoming_length]),[[26,26],[29,29],[33,33],[34,4]]);
return{schema:"p196.lengthfive398.four_collision.source_author_static_checks.v1",status:rows.every(x=>x.status==="PASS")?"PASS_STATIC_SOURCE_BINDINGS":"HELD",checks:rows,passes:rows.filter(x=>x.status==="PASS").length,failures:rows.filter(x=>x.status==="FAIL").length,source:H.describe(src),prior889_replayed:0,old_finite_checks_replayed:0,Lean_calls:0,physical_predicate_calls:0,length_facts:lengthFacts,source_status:"UNCOMPILED"};
}
