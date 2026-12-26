function reviewOuterOne(input) {
 const source=input.source, audit=input.audit, short=input.short, foundation=input.foundation;
 const checks=[], add=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});if(!pass)throw Error(name);};
 const norm=s=>s.replace(/\s+/g," ").trim();
 const module="P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage";
 const names=["outer_one_tail_constraints","allowed_tail_numeric_realization","actual196_outer_one_tail_constraints","actual196_one_ten_third_at_least_eight"];
 const regions=s=>{const starts=[...s.matchAll(/^(?:(?:private )?(?:theorem|def)) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(starts.map((m,i)=>{let e=i+1<starts.length?starts[i+1].index:s.indexOf("\n#print axioms",m.index);if(e<0)e=s.length;let t=s.slice(m.index,e).replace(/\s*\/--[\s\S]*$/,"").trimEnd();return[m[1],t];}));};
 const r=regions(source), old=regions(short);
 const declarations=[...source.matchAll(/^theorem (\w+)([\s\S]*?) := by/gm)];
 const examples=[...audit.matchAll(/^example ([\s\S]*?) := by\n\s+exact ([^\n]+)/gm)];
 add("one accepted Foundation import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Foundations.LychrelDigitSums"]));
 add("module namespace",source.includes("namespace "+module+"\n")&&source.trimEnd().endsWith("end "+module));
 add("four ordered public names",JSON.stringify(declarations.map(m=>m[1]))===JSON.stringify(names));
 add("four imported examples",examples.length===4);
 add("audit imports exact new module",audit.startsWith("import "+module+"\n"));
 for(const [label,text] of [["source",source],["audit",audit]]) {
  add(label+" exact full axiom commands",JSON.stringify([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]))===JSON.stringify(names.map(n=>module+"."+n)));
  add(label+" resource options exact",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>text.includes(s)));
  add(label+" no proof escape",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(text.replace(/^#print axioms.*$/gm,""))));
  add(label+" no warning suppression",!text.includes("linter.")&&!text.includes("diagnostics false"));
 }
 for(const name of ["nongrowing_outer_scalar","growing_outer_one_scalar","nongrowing_impossible","same_canonical_columns"])add("exact reused helper "+name,r[name]===old[name]);
 add("AllowedTail exact local definition",norm(r.AllowedTail)==="def AllowedTail (j k : Nat) : Prop := j ≤ 10 ∧ k ≤ 18 ∧ (j = 0 → 9 ≤ k) ∧ (0 < j → j ≤ k + 2 ∧ k ≤ j + 9)");
 const metas=JSON.parse(input.publicTypes), fullPublic={},fullExpanded={},types=[];
 const expand=(j,k)=>j+" ≤ 10 ∧ "+k+" ≤ 18 ∧ ("+j+" = 0 → 9 ≤ "+k+") ∧ (0 < "+j+" → "+j+" ≤ "+k+" + 2 ∧ "+k+" ≤ "+j+" + 9)";
 for(let i=0;i<4;i++){
   const m=metas[i],raw=declarations[i][2].trim(),expanded=(m.binders+" :\n    "+m.type).trim(),ex=examples[i][1].trim();
   add("author ordered endpoint "+i,m.name===names[i]);
   add("full expanded audit type "+i,norm(expanded)===norm(ex));
   add("exact audit application "+i,examples[i][2]===module+"."+names[i]+" "+m.args);
   let canonical=norm(raw);
   if(i===0)canonical=canonical.replace("AllowedTail (nextColumns p L 1) (nextColumns p L 2)",expand("(nextColumns p L 1)","(nextColumns p L 2)"));
   if(i===1)canonical=canonical.replace("AllowedTail j k",expand("j","k"));
   if(i===2)canonical=canonical.replace("AllowedTail (columnSum d W 1) (columnSum d W 2)",expand("(columnSum d W 1)","(columnSum d W 2)"));
   add("definitionally expanded complete source type "+i,canonical===norm(ex));
   fullPublic[module+"."+names[i]]=raw;fullExpanded[module+"."+names[i]]=ex;
   types.push({endpoint:module+"."+names[i],source_type:raw,expanded_audit_type:ex,args:m.args.split(" "),argument_count:m.args.split(" ").length,expansion:"AllowedTail definition expansion plus whitespace rendering only"});
 }
 add("public argument counts",JSON.stringify(types.map(x=>x.argument_count))==="[5,3,6,7]");

 const requiredAPIs=["carry_bounded","folded_carry_transition","folded_emission_no_overflow","folded_emission_overflow","next_column_overflow_outer","valid_word_realizable","representation_next","value_injective","canonical_exists","numeric196_width_bounds","decimalLength_of_canonical","canonical_admissible","orbit_positive"];
 const apiSignatures={};
 for(const name of requiredAPIs){const re=new RegExp("(?:theorem|def) "+name+"\\b"),m=re.exec(foundation);add("accepted Foundation declaration "+name,!!m);const e=foundation.indexOf(":= by",m.index);apiSignatures[name]=foundation.slice(m.index,e<0?m.index+1000:e).trim();}
 const flow=[
 ["two reflected cuts distinct","(x + c) / 10 = b"],
 ["second actual reflected equation","(y + d) / 10 = c"],
 ["actual high L-1 bound","carry_bounded p L ha.2.2.1 (L - 1)"],
 ["actual high L-2 bound","carry_bounded p L ha.2.2.1 (L - 2)"],
 ["actual high L-3 bound","carry_bounded p L ha.2.2.1 (L - 3)"],
 ["low second carry exact","carry p 2 = (p 1 + 1) / 10"],
 ["first delayed high output","extended p L (L - 1) = (10 + carry p (L - 1)) % 10"],
 ["second delayed high output","extended p L (L - 2) = (p 1 + carry p (L - 2)) % 10"],
 ["all finite pairs quantified","∀ j k : Fin 19, AllowedTail j.val k.val →"],
 ["all eight witness coordinates quantified","(∀ i : Fin 8,"],
 ["positive numeric realization API","valid_word_realizable (witnessColumns j k) 8"],
 ["actual numeric successor API","representation_next n d (witnessColumns j k) 8 hcan hcols"],
 ["canonical successor width pinned","rw [hf.2.2.1] at he hnext"],
 ["actual zero-time accepted width API","DecimalWidthGrowth.numeric196_width_bounds 0"],
 ["same current canonical row","have hcur : Canonical (step (orbit 196 t)) d W := hc"],
 ["actual predecessor admissibility","NormalizationBridge.canonical_admissible (orbit 196 t) e L hprev"],
 ["same width identification","have hwidth : W = nextWidth p L :="],
 ["actual width4 to prior width3","have hL : 3 ≤ L := by omega"],
 ["actual column1 transport","have hout1 : columnSum d (nextWidth p L) 1 = nextColumns p L 1"],
 ["actual column2 transport","have hout2 : columnSum d (nextWidth p L) 2 = nextColumns p L 2"],
 ["actual tail theorem consumes SAME predecessor","exact outer_one_tail_constraints p L ha hL hz"],
 ["corollary uses positive-tail lower inequality","have hlow := (hr.2.2.2 hpos).1"]
 ];
 for(const [name,needle] of flow)add(name,source.includes(needle));

 add("finite witness uses kernel decide",r.witness_certificate.endsWith(":= by\n  decide"));
 add("generic all-clock split",r.outer_one_tail_constraints.includes("by_cases hng : carry p L = 0")&&r.outer_one_tail_constraints.includes("have hg : carry p L = 1 := by omega"));
 add("even width8 center impossible",r.allowed_tail_numeric_realization.includes("intro i hi he\n      omega"));
 add("positive predecessor preserved",r.allowed_tail_numeric_realization.includes("⟨n, d, hn, hcan, hcols⟩")&&types[1].source_type.includes("0 < n ∧ Canonical n d 8"));
 add("first canonical width4 explicit",types[2].source_type.includes("(hW : 4 ≤ W)")&&types[3].source_type.includes("(hW : 4 ≤ W)"));
 add("no claimed actual196 occurrence",!r.allowed_tail_numeric_realization.includes("orbit 196"));
 const allowed=(j,k)=>j<=10&&k<=18&&(j!==0||k>=9)&&(j===0||(j<=k+2&&k<=j+9));
 const scalar=[];for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++){
   if(Math.floor((x+c)/10)!==b||Math.floor((y+d)/10)!==c)continue;
   const j=(x+1)%10+b,k=(y+Math.floor((x+1)/10))%10+(x+c)%10;
   scalar.push({x,y,b,c,d,j,k,pass:allowed(j,k)});
 }
 add("complete independent bounded scalar implications",scalar.length===722&&scalar.every(x=>x.pass),{assignments:scalar.length,enumerated_domain:2888});
 const authorScalar=JSON.parse(input.scalarChecks),scalarKey=x=>[x.x,x.y,x.b,x.c,x.d,x.j,x.k].join(",");
 add("saved scalar data matches independently derived values",JSON.stringify(scalar.map(scalarKey).sort())===JSON.stringify(authorScalar.map(scalarKey).sort()));

 const sub=(a,b)=>Math.max(0,a-b);
 const parameters=(j,k)=>j===0?[9,k===9?9:sub(k,10),0]:j===1?[0,k===10?9:k,k===10?18:0]:k===sub(j,2)?[j+8,9,0]:k<=j+7?[j+8,sub(k+1,j),0]:k===j+8?[j+8,18,0]:[sub(j,1),9,18];
 add("piecewise witness matches actual Lean body",norm(r.witnessParameters)===norm(`private def witnessParameters (j k : Nat) : Nat × Nat × Nat :=
  if j = 0 then (9, if k = 9 then 9 else k - 10, 0)
  else if j = 1 then (0, if k = 10 then 9 else k, if k = 10 then 18 else 0)
  else if k = j - 2 then (j + 8, 9, 0)
  else if k ≤ j + 7 then (j + 8, k + 1 - j, 0)
  else if k = j + 8 then (j + 8, 18, 0)
  else (j - 1, 9, 18)`));
 add("witness row matches actual Lean body",norm(r.witnessColumns)===norm(`private def witnessColumns (j k : Nat) : Nat → Nat :=
  let v := witnessParameters j k
  fun i => ([10, v.1, v.2.1, v.2.2, v.2.2, v.2.1, v.1, 10] : List Nat).getD i 0`));
 function foldedStep(row){let carry=0;const digits=[],carries=[0];for(const x of row){const total=x+carry;digits.push(total%10);carry=Math.floor(total/10);carries.push(carry);}if(carry)digits.push(carry);return{width:digits.length,row:digits.map((x,i)=>x+digits[digits.length-1-i]),carries};}
 const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 const numericColumns=n=>{const d=n.toString().split("").reverse().map(Number);return d.map((x,i)=>x+d[d.length-1-i]);};
 const constructions=[],perJ={};
 for(let j=0;j<19;j++)for(let k=0;k<19;k++){
  if(!allowed(j,k))continue;const [x,y,z]=parameters(j,k),row=[10,x,y,z,z,y,x,10],out=foldedStep(row);
  const bounded=row.every(v=>Number.isInteger(v)&&v>=0&&v<=18),symmetric=row.every((v,i)=>v===row[7-i]);
  const digits=new Array(8).fill(0);for(let i=0;i<4;i++){digits[i]=i===0?1:Math.min(9,row[i]);digits[7-i]=row[i]-digits[i];}
  const n=BigInt(digits.slice().reverse().join("")),next=n+reverse(n),cols=numericColumns(next);
  const pass=bounded&&symmetric&&row[0]>0&&out.width===9&&out.row[0]===1&&out.row[1]===j&&out.row[2]===k&&n>0n&&n.toString().length===8&&next.toString().length===9&&JSON.stringify(numericColumns(n))===JSON.stringify(row)&&JSON.stringify(cols)===JSON.stringify(out.row);
  constructions.push({j,k,parameters:[x,y,z],row,output:out.row,n:n.toString(),next:next.toString(),pass});perJ[j]=(perJ[j]||0)+1;
 }
 add("all 361 finite implications checked; 128 constructive antecedents",constructions.length===128&&constructions.every(x=>x.pass),{quantified_pairs:361,allowed_pairs:128});
 const ac=JSON.parse(input.constructiveChecks),byKey=new Map(ac.map(x=>[[x.j,x.k].join(","),x]));
 add("all saved piecewise constructions match",ac.length===128&&constructions.every(x=>{const y=byKey.get([x.j,x.k].join(","));return y&&JSON.stringify(y.parameters)===JSON.stringify(x.parameters)&&JSON.stringify(y.row)===JSON.stringify(x.row)&&JSON.stringify(y.output)===JSON.stringify(x.output);}));

 const edgeCases=[];for(let L=3;L<=4;L++)for(let outer=1;outer<=18;outer++)for(let x=0;x<=18;x++){
   if(L===3&&x%2!==0)continue;const row=L===3?[outer,x,outer]:[outer,x,x,outer],out=foldedStep(row);
   edgeCases.push({L,row,output:out.row,qualifies:out.row[0]===1,pass:out.row[0]!==1||allowed(out.row[1],out.row[2])});
 }
 add("minimum odd/even widths and overlapping cuts",edgeCases.length===522&&edgeCases.every(x=>x.pass),{admissible_rows:edgeCases.length,outer_one_rows:edgeCases.filter(x=>x.qualifies).length});
 add("j=0 lower endpoint exact",constructions.filter(x=>x.j===0).every(x=>x.k>=9)&&constructions.some(x=>x.j===0&&x.k===9));
 add("j=10 third lower bound exact",constructions.filter(x=>x.j===10).every(x=>x.k>=8)&&constructions.some(x=>x.j===10&&x.k===8));
 add("j=1 permits third zero",constructions.some(x=>x.j===1&&x.k===0));
 const peer=JSON.parse(input.shortPeer);
 add("genuine reused Short peer",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.reviewed_commit==="2e464caa2d0debe24d3801b88db904936a84ba54"&&peer.native_acceptance===false&&peer.checks_failed===0&&peer.blockers.length===0);
 return {checks_passed:checks.length,checks_failed:0,checks,module,endpoints:names.map(n=>module+"."+n),full_public_types:fullPublic,full_expanded_types:fullExpanded,type_bindings:types,accepted_foundation_signatures:apiSignatures,scalar_assignments:scalar.length,scalar_domain:2888,scalar,finite_pairs:361,constructive_assignments:constructions.length,constructions,allowed_count_by_j:perJ,minimum_width_assignments:edgeCases.length,minimum_width_qualifying_rows:edgeCases.filter(x=>x.qualifies).length,native_executions:0,inverse_search_executions:0,original_payload_reads:0};
}


function checkScalarRevision(input) {
 const checks=[],add=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},delta=JSON.parse(input.delta);
 let text=input.before;const executed=[];
 for(let i=0;i<delta.changes.length;i++){const p=delta.changes[i],at=text.indexOf(p.old);add("unique scalar patch "+i,at>=0&&text.indexOf(p.old,at+p.old.length)<0);executed.push({...p,offset:at});text=text.slice(0,at)+p.new+text.slice(at+p.old.length);}
 add("whole scalar forward inverse target",text===input.after);
 for(let i=executed.length-1;i>=0;i--){const p=executed[i];add("reverse patch bytes "+i,text.slice(p.offset,p.offset+p.new.length)===p.new);text=text.slice(0,p.offset)+p.old+text.slice(p.offset+p.new.length);}
 add("whole original source recovered",text===input.before);
 add("whole audit unchanged",input.oldAudit===input.newAudit);
 const regions=s=>{const starts=[...s.matchAll(/^(?:(?:private )?(?:theorem|def)) ([A-Za-z0-9_]+)/gm)];return Object.fromEntries(starts.map((m,i)=>{let e=i+1<starts.length?starts[i+1].index:s.indexOf("\n#print axioms",m.index);if(e<0)e=s.length;return[m[1],s.slice(m.index,e).replace(/\s*\/--[\s\S]*$/,"").trimEnd()];}));};
 const a=regions(input.before),b=regions(input.after);
 add("declaration inventory unchanged",JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)));
 for(const n of Object.keys(a).filter(n=>!["tail_scalar","growing_tail_constraints"].includes(n)))add("complete unchanged declaration "+n,a[n]===b[n]);
 add("four Nat arbitrary-y scalar",b.tail_scalar.includes("(x y b c : Nat) (hx : x ≤ 18)")&&!b.tail_scalar.includes("y ≤")&&!b.tail_scalar.includes("hback2"));
 add("scalar proof body unchanged",a.tail_scalar.split(":= by")[1]===b.tail_scalar.split(":= by")[1]);
 add("actual first reflected cut retained",b.growing_tail_constraints.includes("hb hc hback1'")&&b.growing_tail_constraints.includes("(p 1 + carry p (L - 2)) / 10 = carry p (L - 1)"));
 add("unused second reflected context removed",!b.growing_tail_constraints.includes("hback2")&&!b.growing_tail_constraints.includes("hindex2")&&!b.growing_tail_constraints.includes("have hd"));
 const allowed=(j,k)=>j<=10&&k<=18&&(j!==0||k>=9)&&(j===0||(j<=k+2&&k<=j+9)),cases=[];
 for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let y=0;y<10;y++){const b=Math.floor((x+c)/10),j=(x+1)%10+b,k=(y+Math.floor((x+1)/10))%10+(x+c)%10;cases.push({x,y,b,c,j,k,pass:allowed(j,k)});}
 add("all380 reduced residue states",cases.length===380&&cases.every(c=>c.pass));
 const authored=JSON.parse(input.cases),key=x=>[x.x,x.y,x.b,x.c,x.j,x.k].join(",");
 add("all authored reduced states independently match",JSON.stringify(cases.map(key).sort())===JSON.stringify(authored.map(key).sort()));
 return{checks_passed:checks.length,checks_failed:0,checks,patches:executed,reduced_cases:cases,arbitrary_y_justification:"y appears only inside (y+a)%10. Replacing y by y%10 preserves this expression; all10 residues are covered for every x,c. This is an exact periodic reduction, not a bound on y.",native_executions:0};
}
