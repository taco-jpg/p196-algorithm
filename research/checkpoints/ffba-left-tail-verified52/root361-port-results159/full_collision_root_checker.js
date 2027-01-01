function reviewFullCollision(B,input,sources,id){
 const [old,std0,qualification,current,C,cases]=B,checks=[],same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ok=(name,v)=>{if(!v)throw Error(name);checks.push({name,passed:true});};
 const owners={...old.owners,[current.complete_additional_import_owner.module]:current.complete_additional_import_owner};
 for(const s of current.subjects)owners[s.module]=s;
 const std={...std0.full_standard_owners,...C.complete_new_Std_owner};
 for(const[n,o]of Object.entries(owners))ok("whole_project:"+n,same(id(o.full_text),o.identity));
 for(const[n,o]of Object.entries(std))ok("whole_Std:"+n,same(id(o.full_text),o.identity));
 for(const c of C.project_captures){const o=owners[c.module];ok("project_capture:"+c.module+"."+c.name,!!o&&same(o.identity,c.owner_identity)&&o.full_text.slice(c.start_utf16,c.end_utf16)===c.full_declaration&&same(id(c.full_declaration),c.capture_identity));}
 for(const c of C.standard_captures){const o=std[c.path];if(c.kind==="GENERATED_STRUCTURE_EXTENSION"){ok("generated_Prod_ext",c.name==="Prod.ext"&&same(o.identity,c.owner_identity)&&o.full_text.includes(c.exact_generating_directive)&&c.exact_generating_directive==="attribute [ext] Prod PProd Sigma PSigma"&&same(std["Init/Prelude.lean"].identity,c.structure_owner)&&c.contract_used==="{α : Type u} → {β : Type v} → {p q : Prod α β} → p.fst = q.fst → p.snd = q.snd → p = q");}else ok("Std_capture:"+c.path+":"+c.name,!!o&&same(o.identity,c.owner_identity)&&o.full_text.slice(c.start_utf16,c.end_utf16)===c.full_declaration&&same(id(c.full_declaration),c.capture_identity));}
 for(let j=0;j<current.subjects.length;j++){const s=current.subjects[j],clean=s.full_text.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok("exact_subject:"+s.module,s.full_text===sources[j]&&same(id(s.full_text),s.identity));
 ok("ordinary_proofs:"+s.module,!/\b(sorry|admit|native_decide|axiom|unsafe|implemented_by)\b/.test(clean));
 const audits=[...s.full_text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>s.namespace+"."+x[1]);
 ok("ordered_audits:"+s.module,eq(audits,s.audit_names)&&audits.length===4);
 ok("complete_imported_audits:"+s.module,same(id(s.imported_audit.full_text),s.imported_audit.identity)&&s.audit_names.every(n=>s.imported_audit.full_text.includes("#print axioms "+n)));
 for(const m of [...s.full_text.matchAll(/^import (P196\.\S+)$/gm)])ok("bound_import:"+s.module+":"+m[1],!!owners[m[1]]);
 }
 const D=cases.selected_proof_data.value,O=JSON.parse(cases.exact_two_word_layer_data.full_text),P=input.tables.image481;
 ok("full_layer_text_identity",same(id(cases.exact_two_word_layer_data.full_text),cases.exact_two_word_layer_data.identity));
 ok("complete_source_regeneration",Function("return ("+current.deterministic_full_source_generator.full_text+");")()(O,P,D)===sources[1]);
 const W=Function("return ("+input.weightedFactory+");")()(input.tables,2,150000,8192),N=523*30*481*9*11*3;
 for(const[i,e]of D.baseEdges.entries()){ok("base_bounds:"+i,[e.source,e.target].every(x=>Number.isSafeInteger(x)&&0<=x&&x<N)&&0<=e.input&&e.input<19);ok("base_transition:"+i,W.step(0,e.source,e.input)===e.target);}
 const canon=a=>[...new Set(a.map(x=>JSON.stringify(x)))].sort(),key=s=>JSON.stringify([s.base,canon(s.pairs),canon(s.extras)]);
 for(const[i,l]of D.live.entries()){ok("complete_live_arcs:"+i,eq(canon(l.arcs),canon(P.arcs[l.p].filter(e=>e.output===l.o))));ok("complete_live_ends:"+i,eq(canon(l.ends),canon(P.ends[l.p].filter(e=>e.extra===l.o))));}
 function child(d,c,a){if(d===1)return W.step(0,c,a);const r=D.move1.filter(m=>m.source===c&&m.input===a);if(r.length!==1)throw Error("Unique child step absent");return r[0].target;}
 function advance(d,s,a){const pairs=[],extras=[];for(const[p,c]of s.pairs){for(const e of P.arcs[p])if(e.output===a)pairs.push([e.target,child(d,c,e.input)]);for(const e of P.ends[p])if(e.extra===a)extras.push([c,e.inputCenter===null?0:e.inputCenter/2+1]);}return{base:W.step(0,s.base,a),pairs,extras};}
 for(const d of[1,2]){ok("complete_initial_layer:"+d,key(O.banks[d][0])===key({base:0,pairs:[[0,0],[1,0]],extras:[]}));for(const m of d===1?D.move1:D.move2)ok("complete_layer_step:"+d+":"+m.source+"/"+m.input,key(advance(d,O.banks[d][m.source],m.input))===key(O.banks[d][m.target]));}
 for(const r of O.words){const xs=[...r.word.slice(0,-1)].map(c=>c.charCodeAt(0)-97);ok("count:"+r.word,xs.length===8&&r.count===8);let carry=0;for(const a of xs)carry=input.carry.table[carry][a<9?0:a===9?1:2];ok("carry_center:"+r.word,carry===0&&r.carry===0&&r.word.endsWith("A")&&r.center_slot===0);for(const d of[1,2]){const t=r["depth"+d];ok("trace_shape:"+d+":"+r.word,t.length===9&&t[0]===0&&t.at(-1)===8);for(let i=0;i<xs.length;i++)ok("trace_step:"+d+":"+r.word+":"+i,key(advance(d,O.banks[d][t[i]],xs[i]))===key(O.banks[d][t[i+1]]));}}
 ok("exact_common_final",key(O.banks[2][8])===key(O.final_state)&&O.final_state.base===133018334&&eq(O.final_state.pairs,[[3,18],[24,19]])&&O.final_state.extras.length===0);
 function coefficients(w){const a=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),s=w.charCodeAt(w.length-1)-65;return a.concat(s?[2*(s-1)]:[],a.slice().reverse());}
 function next(w){const q=coefficients(w),d=[];let c=0;for(const x of q){const z=x+c;d.push(z%10);c=Math.floor(z/10);}if(c)d.push(c);let out="";for(let i=0;i<Math.floor(d.length/2);i++)out+=String.fromCharCode(97+d[i]+d[d.length-1-i]);return out+String.fromCharCode(d.length%2?66+d[Math.floor(d.length/2)]:65);}
 const R=cases.original_physical_rows.value;ok("path_counts",R.original_rows.length===42&&R.prefix_count===32&&R.tail_count===10&&R.source_words.length===44);
 for(const r of R.original_rows){const q=coefficients(r.source);ok("source_admissible:"+r.row,q.length>0&&q[0]>0&&q.every(x=>0<=x&&x<=18)&&eq(q,q.slice().reverse())&&(q.length%2===0||q[(q.length-1)/2]%2===0));ok("original_step:"+r.row,next(r.source)===r.target);}
 ok("single_substitution",R.source_words[0]==="hK"&&R.source_words[32]==="qqengjchA"&&R.source_words[33]==="kdnerjkhA"&&R.source_words[43]==="behecdggciA");
 ok("original_Bad",coefficients("behecdggciA").length===20&&coefficients("behecdggciA").every(x=>x<=9));
 ok("omitted_switch_index",sources[0].includes("if i.val < 32 then i.val else i.val + 1"));
 ok("original_closed_safe",sources[0].includes("∀ (L : Nat) (q : Nat → Nat), Admissible L q →")&&sources[0].includes("BadWord L q → ¬ P (foldPrefix L q)"));
 ok("existing_full_signature",sources[1].includes("(hFactor : FactorsThrough P FixedDepthTwoImageProjection.fullRawSignature)")&&sources[1].includes("FixedDepthTwoImageProjection.fullRawSignature switchInput =\n      FixedDepthTwoImageProjection.fullRawSignature switchAlias"));
 ok("same_reached_witness",sources[1].includes("exact ⟨s, Eq.mp (congrFun hr s) hs, hk⟩")&&sources[1].includes("exact ⟨s, Eq.mpr (congrFun hr s) hs, hk⟩"));
 ok("symbolic_child_decode",sources[1].includes("exact (machine A A).decode_encodeMask _")&&sources[1].includes("zero => exact initial_mask A A"));
 ok("public_base_audit",sources[1].includes("\ntheorem concrete_base_facts :")&&!sources[1].includes("private theorem concrete_base_facts"));
 return{schema:"P196_ROOT_FULL_DEPTH_TWO_COUNT_TEN_SOURCE_PEER_CHECKS_V1",status:"ALL_STATIC_CHECKS_PASS_NATIVE_PENDING",check_count:checks.length,checks,counts:{project_owners:Object.keys(owners).length,standard_owners:Object.keys(std).length,project_captures:C.project_captures.length,standard_captures:C.standard_captures.length,base_rows:D.baseEdges.length,live_rows:D.live.length,inner_steps:D.move1.length,outer_steps:D.move2.length,original_steps:R.original_rows.length},scope:"Exact two ordinary Lean sources, still uncompiled. Original closed/safe seed predicates cannot factor through the stated full signature if these sources pass native verification. No literal196 palindrome, no all-time safety claim."};
}