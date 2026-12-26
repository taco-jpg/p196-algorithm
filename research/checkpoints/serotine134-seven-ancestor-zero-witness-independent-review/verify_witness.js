function reviewSevenAncestorZeroWitness(I,U,D){
 const checks=[],C=(id,p,detail)=>checks.push({id,status:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b),S=I.source,A=I.audit,api=I.api,doc=I.exact,module=api.module;
 const H=t=>{const b=U.utf8encode(t),g=D.gitCreate(b.length);D.update(g,b);return {bytes:b.length,sha256:U.sha256(b),git_blob:D.finish(g)};};
 C("source_identity",eq(H(S),{bytes:29328,sha256:"5f92ad33c1388d091b40fdd1e37797a60e6cb1f093523708f5abcb734295cd15",git_blob:"dcfc788fd9de0b547e2f1ec11be798f39e4124ea"}));
 C("audit_identity",eq(H(A),{bytes:3989,sha256:"8f83bed3dde3e9d2cd3b92569fc7e789eb4feaf6131b1a231436f325190a6b49",git_blob:"9e00fe3a8d542db67e4630a5847edcc2f0e7553c"}));
 C("paired_origin",api.source_snapshot==="57f92f54cea7b533ec6e1656e6be9165a8e10431");
 C("module_namespace",module==="P196.Actual196NongrowthAdjacency.SevenAncestorSeventeenResidueZeroWitness"&&S.includes("namespace "+module)&&S.includes("end "+module));
 C("Foundation_only",eq(Array.from(S.matchAll(/^import (\S+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
 C("audit_import",eq(Array.from(A.matchAll(/^import (\S+)$/gm),m=>m[1]),[module]));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])C("retained_option:"+option,S.includes("set_option "+option)&&A.includes("set_option "+option));
 const clean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 C("no_unproved_or_unsafe_proof_route",!/^\s*(?:axiom|constant|opaque|unsafe|partial)\b/m.test(clean)&&!/(?:\bsorry\b|\badmit\b|sorryAx|native_decide|run_tac|implemented_by|extern|trustCompiler)/.test(clean));
 C("no_runtime_or_test_commands",!/^\s*#(?:eval|reduce)\b/m.test(clean));
 const publics=Array.from(S.matchAll(/^theorem (\w+)/gm),m=>m[1]),endpoints=publics.map(n=>module+"."+n);
 C("four_selected_public_theorems",publics.length===4&&eq(endpoints,api.ordered_endpoints));
 const publicDefs=Array.from(S.matchAll(/^def (\w+)\s*:\s*([^\n]+?)\s*:=/gm),m=>({name:m[1],type:m[2]}));
 C("two_named_public_word_definitions",eq(publicDefs,[{name:"initialColumns",type:"Nat → Nat"},{name:"initialDigits",type:"Nat → Nat"}]));
 C("source_four_axiom_queries",eq(Array.from(S.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),endpoints));
 C("audit_four_axiom_queries",eq(Array.from(A.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]),endpoints));
 const examples=Array.from(A.matchAll(/^example([\s\S]*?) := by\n  exact (\S+)/gm),m=>({raw:m[1]+" ",endpoint:m[2]}));
 C("four_complete_imported_examples",examples.length===4&&eq(examples.map(e=>e.endpoint),endpoints));
 const types={},rawTypes={},typePins={};
 for(let i=0;i<publics.length;i++){
  const mark="theorem "+publics[i],at=S.indexOf(mark)+mark.length,end=S.indexOf(":=",at),raw=S.slice(at,end),fqn=endpoints[i];
  types[fqn]=raw.trim();rawTypes[fqn]=raw;typePins[fqn]=H(raw.trim());
  C("source_complete_type:"+publics[i],raw===api.raw_public_types[fqn]&&raw.trim()===api.full_public_types[fqn]);
  C("imported_complete_type:"+publics[i],examples[i].raw===raw&&examples[i].raw.trim()===types[fqn]);
  C("colon_preserved_zero_external_arguments:"+publics[i],raw.trim().startsWith(":"));
 }
 const declRe=/^(?:(?:private|noncomputable) )?(?:def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)/gm;
 function declarations(text){const m=Array.from(text.matchAll(declRe));return Object.fromEntries(m.map((a,i)=>[a[1],text.slice(a.index,i+1<m.length?m[i+1].index:text.indexOf("\nend ",a.index))]));}
 const current=declarations(S),prior=declarations(I.priorSource),reuse={};
 for(const name of ["asColumns","next_state_congr","advance","carry_of_state"]){reuse[name]={current:H(current[name]),prior:H(prior[name]),identical:current[name]===prior[name]};C("exact_genuine_prior_reuse:"+name,reuse[name].identical);}
 C("genuine_prior_review_origin",I.priorReview.reviewed_commit==="ff85102382e8c86684ba3a49d430ac15bc5210c4"&&I.priorReview.status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.priorReview.native_acceptance===false);
 C("Foundation_source_pin",eq(H(I.foundation),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}));
 for(const name of ["Canonical","columnSum","carry","output","extended","nextColumns","nextWidth","Admissible","carry_congr_upto","output_congr_upto","extended_congr_upto","iterPairs","step","orbit","Palindrome"])C("actual_imported_API_present:"+name,new RegExp("^(?:def|theorem) "+name+"\\b","m").test(I.foundation));
 const rowMatches=Array.from(S.matchAll(/^private def row(\d+) : List Nat := (\[[^\n]+\])$/gm));
 const rows=rowMatches.map(m=>JSON.parse(m[2]));
 C("17_exact_literal_row_indices",rowMatches.length===17&&rowMatches.every((m,i)=>Number(m[1])===i));
 C("literal_rows_match_metadata",eq(rows,doc.rows));
 const digits=JSON.parse(S.match(/def initialDigits : Nat → Nat :=\n  asColumns (\[[^\n]+\])/)[1]),N=3049191999135602001740806000n;
 const digitsOf=n=>Array.from(n.toString()).reverse().map(Number);
 const value=ds=>ds.reduce((s,d,i)=>s+BigInt(d)*10n**BigInt(i),0n);
 const reverseArithmetic=n=>{let r=0n;while(n>0n){r=r*10n+n%10n;n/=10n;}return r;};
 const reverseString=n=>BigInt(Array.from(n.toString()).reverse().join(""));
 const folded=ds=>ds.map((d,i)=>d+ds[ds.length-1-i]);
 C("canonical_exact_digits",digits.length===28&&digits.every(d=>Number.isInteger(d)&&d>=0&&d<=9)&&digits[27]>0&&value(digits)===N&&eq(digits,digitsOf(N)));
 C("canonical_initial_fold",eq(rows[0],folded(digits)));
 C("actual_residue_mod11",N%11n===0n);C("actual_residue_mod9",N%9n===7n);
 C("source_ancestor_literal",api.scope.initial_number===N.toString()&&doc.initialNumber===N.toString()&&eq(doc.initialDigits,digits));
 const states=[N];for(let k=0;k<17;k++){C("two_independent_reverse_methods:"+k,reverseArithmetic(states[k])===reverseString(states[k]));states.push(states[k]+reverseArithmetic(states[k]));}
 C("eighteen_numeric_values_match_metadata",eq(states.map(String),doc.numericRows));
 const stepMatches=Array.from(S.matchAll(/^private theorem numeric_step(\d+) :\n    Lychrel196\.step (\d+) = (\d+) := by decide$/gm));
 C("17_ground_numeric_step_certificates",stepMatches.length===17);
 for(let k=0;k<17;k++)C("numeric_certificate_exact:"+k,Number(stepMatches[k][1])===k&&BigInt(stepMatches[k][2])===states[k]&&BigInt(stepMatches[k][3])===states[k+1]);
 const orbitMatches=Array.from(S.matchAll(/^private theorem numeric_orbit(\d+)\s*:\s*Lychrel196\.orbit (\d+) (\d+) = (\d+) :=/gm));
 C("18_orbit_equality_certificates",orbitMatches.length===18);
 for(let k=0;k<18;k++)C("orbit_literal_and_index:"+k,Number(orbitMatches[k][1])===k&&BigInt(orbitMatches[k][2])===N&&Number(orbitMatches[k][3])===k&&BigInt(orbitMatches[k][4])===states[k]);
 const carries=[],transitionOutputs=[];
 for(let k=0;k<17;k++){
  const q=rows[k],ds=digitsOf(states[k]),c=[0];
  for(let i=0;i<q.length;i++)c.push(Math.floor((q[i]+c[i])/10));carries.push(c);
  C("SAME_numeric_fold_row:"+k,eq(q,folded(ds)));
  C("actual_width_row:"+k,q.length===ds.length);
  C("admissible_literal_row:"+k,q.length>0&&q[0]>0&&q.every((v,i)=>Number.isInteger(v)&&v>=0&&v<=18&&v===q[q.length-1-i]&&(i!==q.length-1-i||v%2===0)));
  C("actual_carry_bits:"+k,c.every(v=>v===0||v===1));
  const output=q.map((v,i)=>(v+c[i])%10),full=c[q.length]?output.concat(c[q.length]):output;
  C("carry_emission_equals_actual_next_digits:"+k,eq(full,digitsOf(states[k+1])));
  if(k<16){const next=folded(full);transitionOutputs.push(next);C("folded_transition:"+k,eq(next,rows[k+1]));C("folded_step_certificate_wiring:"+k,new RegExp("private theorem step"+k+" :\\n    nextWidth \\(asColumns row"+k+"\\) row"+k+"\\.length = row"+(k+1)+"\\.length").test(S));}
 }
 C("incoming_clock_actual",eq(carries.slice(0,7).map(c=>c.at(-1)),[0,0,1,0,0,1,0]));
 C("future_clock_actual",eq(carries.slice(7,16).map(c=>c.at(-1)),[0,1,0,1,0,0,1,0,0]));
 C("complete_clock_metadata",eq(carries.slice(0,16).map(c=>c.at(-1)),doc.clock));
 C("row7_width30_and_prefix",rows[7].length===30&&eq(rows[7].slice(0,11),[7,4,9,9,9,1,9,9,9,17,9]));
 C("row7_same_upper_sixth",carries[7][rows[7].length-6]===1);
 C("future_same_heads",eq(rows.slice(7,14).map(q=>q.slice(0,2)),[[7,4],[14,8],[5,13],[11,7],[2,9],[5,9],[11,9]]));
 C("terminal_width33_all_low",rows[16].length===33&&rows[16].every(x=>x<=9));
 const pal=states.map(n=>reverseArithmetic(n)===n);
 C("first_numeric_palindrome_exactly17",pal[17]===true&&pal.slice(0,17).every(v=>v===false)&&states[17].toString()==="880399035932009484900239530993088");
 C("terminal_low_row_is_next_palindrome_digits",value(rows[16])===states[17]&&eq(rows[16],digitsOf(states[17])));
 C("metadata_no_original196_or_global_claim",doc.original196_attachment===false&&api.scope.original196_membership===false&&api.scope.global_P196_resolution===false);
 C("fourth_endpoint_is_specific_generic_negation",types[endpoints[3]].startsWith(":\n    ¬ (∀ (n : Nat)")&&types[endpoints[3]].includes("n % 11 = 0 → n % 9 = 7 → Admissible L f")&&types[endpoints[3]].includes("(iterPairs f L 16).2 i ≤ 9"));
 C("fourth_endpoint_uses_exact_same_witness",S.includes("exact hall 3049191999135602001740806000 initialDigits initialColumns 28\n     hcanonical")||S.includes("exact hall 3049191999135602001740806000 initialDigits initialColumns 28\n    hcanonical hfold hmod11 hmod9 ha hincoming hprefix hupper hclock hheads hterminal"));
 const failed=checks.filter(c=>c.status!=="PASS");
 return{schema:"p196-seven-ancestor-zero-witness-static-checks-v1",status:failed.length?"FAILED":"PASS",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,blockers:failed.map(c=>c.id),full_public_types:types,raw_public_types:rawTypes,full_expanded_types:Object.fromEntries(examples.map(e=>[e.endpoint,e.raw.trim()])),type_pins:typePins,exact_helper_reuse:reuse,arithmetic:{method:"Independent BigInt arithmetic reversal plus decimal-string reversal, and separate digit/carry folded recurrence; author search/reproduction not executed.",initial_number:N.toString(),numeric_values:states.map(String),rows,carries,clock:carries.slice(0,16).map(c=>c.at(-1)),palindromes:pal,first_palindrome:pal.findIndex(Boolean),row7_upper_sixth:carries[7][rows[7].length-6],first_original_196_membership_claim:false},declaration_counts:{all:Object.keys(current).length,public_theorems:publics.length,public_definitions:publicDefs.length},native_calls:0,original_artifact_requests:0,old_proof_replays:0};
}

