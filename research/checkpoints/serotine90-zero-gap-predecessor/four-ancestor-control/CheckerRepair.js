function compare(input) {
  function stripComments(s) {
    let out="", i=0, block=0, line=false;
    while (i<s.length) {
      if (line) { if(s[i]==="\n"){line=false;out+="\n";} else out+=" "; i++; continue; }
      if (block) { if(s.slice(i,i+2)==="/-"){block++;out+="  ";i+=2;} else if(s.slice(i,i+2)==="-/"){block--;out+="  ";i+=2;} else {out+=s[i]==="\n"?"\n":" ";i++;} continue; }
      if(s.slice(i,i+2)==="/-"){block=1;out+="  ";i+=2;continue;}
      if(s.slice(i,i+2)==="--"){line=true;out+="  ";i+=2;continue;}
      out+=s[i++];
    }
    if(block)throw Error("Unclosed block comment");
    return out;
  }
  const norm=s=>s.replace(/\s+/g,"");
  function colonAt(s,start) {
    const pairs={"(":")","[":"]","{":"}"}, stack=[];
    for(let i=start;i<s.length;i++){
      const c=s[i];if(pairs[c])stack.push(pairs[c]);else if([")","]","}"].includes(c)){if(stack.pop()!==c)throw Error("Unbalanced binders");}
      else if(c===":"&&stack.length===0)return i;
    } throw Error("Missing top-level result colon");
  }
  function names(header){
    const groups=[];let i=0;
    while(i<header.length){
      if(/\s/.test(header[i])){i++;continue;}
      if(header[i]!=="(")throw Error("Unexpected explicit header token");
      const start=++i;let depth=1;
      while(i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;i++;}
      if(depth)throw Error("Unclosed binder");
      const inner=header.slice(start,i-1), colon=inner.indexOf(":");
      if(colon<0)throw Error("Untyped binder");
      groups.push(...inner.slice(0,colon).trim().split(/\s+/));
    } return groups;
  }
  function theorem(body,name){
    const s=stripComments(body), re=new RegExp("\\btheorem\\s+"+name+"\\b","g"), ms=[...s.matchAll(re)];
    if(ms.length!==1)throw Error("Expected unique theorem "+name);
    const start=ms[0].index+ms[0][0].length, colon=colonAt(s,start), end=s.indexOf(" := by",colon);
    if(end<0)throw Error("Missing theorem proof delimiter "+name);
    const print=s.indexOf("\n#print axioms",end);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),proof:s.slice(end+6,print<0?s.length:print),names:names(s.slice(start,colon))};
  }
  function audit(body,name){
    const s=stripComments(body), m=/\bexample\b/.exec(s);if(!m)throw Error("Missing audit example");
    const start=m.index+m[0].length,colon=colonAt(s,start),marker=" :=\n  "+name,end=s.indexOf(marker,colon);
    if(end<0)throw Error("Missing terminal audit application "+name);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),application:s.slice(end+4,s.indexOf("\n#print",end)).trim(),names:names(s.slice(start,colon))};
  }
  function balancedAt(s,start){
    if(s[start]!=="(")throw Error("Expected parenthesized result");
    let depth=0;
    for(let i=start;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0)return {inner:s.slice(start+1,i),end:i+1};}
    throw Error("Unbalanced result");
  }
  function outerConjunction(s){
    const a=balancedAt(s,0),tail=s.slice(a.end).trim();if(!tail.startsWith("∧"))throw Error("Missing outer conjunction");
    const btxt=tail.slice(1).trim(),b=balancedAt(btxt,0);if(b.end!==btxt.length)throw Error("Trailing result after outer conjunction");
    return [a.inner,b.inner];
  }

const checks=[];function ck(name,ok,details){checks.push({name,pass:!!ok,details});}
function decl(name){const p=theorem(input.source.body,name),s=stripComments(input.source.body),at=s.indexOf(" := by",s.indexOf("theorem "+name))+6,tail=s.slice(at),m=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(tail);p.proof=m?tail.slice(0,m.index):tail;return p;}
const labels=["A0","A1","S","Q","U","V","R","G","E","B","D","P"],source=stripComments(input.source.body),a=stripComments(input.audit.body);
const endpoints=["canonical_rows","numeric_steps","folded_rows_and_carries","complete_transition_maps","growth_bits","local000_and_terminal_ports","arithmetic_profile_ages22_33","complete_iterate_maps","raw_terminal100_conditions","all_terminal_columns_low","literal_later_nongrowth","matching_mod9_ages22_33","matching_mod99_ages22_33","same_entire_future_from_S","first_palindrome_at_eleven"];
const ex=[...a.matchAll(/\bexample\b/g)];
ck("fifteen_full_imported_contracts",ex.length===15&&endpoints.every((n,j)=>{const start=ex[j].index+7,c=colonAt(a,start),end=a.indexOf(" :=\n  "+n,c),p=decl(n);return end>=0&&norm(a.slice(start,c))===norm(p.header)&&norm(a.slice(c+1,end))===norm(p.result)&&p.names.length===0&&a.slice(end+4).split("\n")[0].trim()===n;}),endpoints);
ck("accepted_two_provider_imports",JSON.stringify(source.match(/^import\s+\S+/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&input.foundation.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&input.prefix.git_blob==="bddb63494cb05566e4013ecc37bb0ad00c35c7d6");
ck("source_safety_and_public_solver_zero",!(/\b(?:sorry|admit|axiom|native_decide|unsafe|extern)\b/.test(source))&&endpoints.every(n=>!(/\b(?:omega|simp_all|aesop|linarith)\b/.test(decl(n).proof))));
ck("all_public_axiom_requests",endpoints.every(n=>source.includes("#print axioms "+n)&&a.includes("#print axioms "+n)));
ck("exact_private_helper_template",input.source.body.includes(input.helperTemplate.body),{origin:input.private_helper_template_origin,changes:0});
function reverse(n){return BigInt(n.toString().split("").reverse().join(""));}
function row(n){const ds=n.toString().split("").reverse().map(Number),q=ds.map((d,i)=>d+ds[ds.length-1-i]),c=[0];for(const v of q)c.push(Math.floor((v+c.at(-1))/10));return{n:n.toString(),digits:ds,q,c,width:ds.length,next:(n+reverse(n)).toString(),pal:n===reverse(n),mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)};}
const rows=labels.map(l=>{const m=source.match(new RegExp("abbrev d"+l+" : Nat → Nat := digitsOf (\\d+)"));if(!m)throw Error("Missing digits "+l);return row(BigInt(m[1]));}),R=Object.fromEntries(labels.map((l,j)=>[l,rows[j]]));
ck("twelve_canonical_rows_and_exact_digit_widths",rows.length===12&&labels.every(l=>{const r=R[l],m=source.match(new RegExp("abbrev q"+l+" : Nat → Nat := columnSum d"+l+" (\\d+)"));return m&&Number(m[1])===r.width&&norm(decl("canonical_rows").result).includes("Canonical"+r.n+"d"+l+r.width)&&r.digits.at(-1)>0&&r.digits.every(x=>x<=9);}),rows.map(r=>({n:r.n,width:r.width})));
const edges=[...decl("numeric_steps").result.matchAll(/step (\d+) = (\d+)/g)];
ck("eleven_exact_numeric_steps",edges.length===11&&edges.every((e,j)=>e[1]===rows[j].n&&e[2]===rows[j+1].n&&rows[j].next===rows[j+1].n));
const lists=[...decl("folded_rows_and_carries").result.matchAll(/List\.ofFn \(fun i : Fin (\d+) => (carry )?q([A-Za-z0-9]+) i\.val\) = \[([^\]]*)\]/g)];
ck("all_twenty_four_exact_pair_and_carry_vectors",lists.length===24&&lists.every(m=>{const r=R[m[3]],want=m[2]?r.c:r.q,got=m[4].split(",").map(x=>Number(x.trim()));return Number(m[1])===want.length&&JSON.stringify(got)===JSON.stringify(want);}));
function stepPair(r){const digits=r.q.map((v,j)=>(v+r.c[j])%10);if(r.c.at(-1))digits.push(r.c.at(-1));return digits.map((d,j)=>d+digits[digits.length-1-j]);}
const widthMaps=[...decl("complete_transition_maps").result.matchAll(/nextWidth q([A-Za-z0-9]+) (\d+) = (\d+)/g)];
ck("eleven_whole_one_step_widths_and_maps",widthMaps.length===11&&widthMaps.every((m,j)=>m[1]===labels[j]&&Number(m[2])===rows[j].width&&Number(m[3])===rows[j+1].width&&rows[j].width+rows[j].c.at(-1)===rows[j+1].width&&JSON.stringify(stepPair(rows[j]))===JSON.stringify(rows[j+1].q)&&norm(decl("complete_transition_maps").result).includes("∀i,i<"+rows[j+1].width+"→nextColumnsq"+labels[j]+rows[j].width+"i=q"+labels[j+1]+"i")));
const growth=[...decl("growth_bits").result.matchAll(/carry q([A-Za-z0-9]+) (\d+) = (\d+)/g)];
ck("all_twelve_growth_bits",growth.length===12&&growth.every((m,j)=>m[1]===labels[j]&&Number(m[2])===rows[j].width&&Number(m[3])===rows[j].c.at(-1)),rows.map(r=>r.c.at(-1)));
const ports=[...decl("local000_and_terminal_ports").result.matchAll(/(?:^|∧)\s*(carry )?q([A-Za-z0-9]+) (\d+) = (\d+)/g)];
ck("all_physical_local_ports_same_rows",ports.length===71&&ports.every(m=>(m[1]?R[m[2]].c:R[m[2]].q)[Number(m[3])]===Number(m[4]))&&R.U.q[3]>=9&&R.D.q[2]<=9,{port_count:ports.length,S:R.S.q.slice(0,7),U:R.U.q.slice(0,4),G:R.G.q.slice(0,4)});
const arithmetic=norm(decl("arithmetic_profile_ages22_33").result);
ck("all_twelve_explicit_moduli_and_width_bounds",rows.every((r,j)=>{const age=22+j;return arithmetic.includes(r.n+"%9="+r.mod9+"∧"+r.n+"%11=0∧"+r.n+"%99="+r.mod99+"∧"+age+"+11≤4*"+r.width+"∧2*"+r.width+"≤"+age+"+7")&&r.mod11===0&&age+11<=4*r.width&&2*r.width<=age+7;}));
const iterates=[["U","G",3],["G","B",2],["G","D",3],["A0","U",4],["A0","D",10],["A0","P",11]],iterResult=norm(decl("complete_iterate_maps").result);
ck("all_six_complete_iterate_maps",iterates.every(([x,y,k])=>{let n=BigInt(R[x].n);for(let j=0;j<k;j++)n+=reverse(n);return n.toString()===R[y].n&&iterResult.includes("(iterPairsq"+x+R[x].width+k+").1="+R[y].width)&&iterResult.includes("∀i,i<"+R[y].width+"→(iterPairsq"+x+R[x].width+k+").2i=q"+y+"i");}),iterates);
const raw=decl("raw_terminal100_conditions"),later=decl("literal_later_nongrowth");
ck("raw_terminal100_and_literal_later_carry_controls",R.G.c.at(-1)===1&&R.E.c.at(-1)===0&&R.B.c.at(-1)===0&&R.D.c.at(-1)===0&&R.G.q.slice(0,3).join()==="10,9,9"&&raw.proof.includes("hMaps"+".2".repeat(7)+".1.2")&&raw.proof.includes("complete_iterate_maps.2.1.2")&&raw.proof.includes("complete_iterate_maps.2.2.1.2")&&later.result.includes("∀ s, 0 < s → s ≤ 3")&&later.result.includes("Canonical (orbit "+R.G.n+" s) f K"));
ck("whole_terminal_field_at_most_seven",R.D.q.length===16&&R.D.q.every(x=>x<=7)&&Math.max(...R.D.q)===7&&norm(decl("all_terminal_columns_low").result).includes("(∀i,i<16→qDi≤7)∧(∀i,i<16→qDi≤9)∧BadWord16qD"),{D:R.D.q,maximum:Math.max(...R.D.q)});
let actual=196n,phases=[];for(let t=0;t<=33;t++){phases.push({mod9:Number(actual%9n),mod11:Number(actual%11n),mod99:Number(actual%99n)});actual+=reverse(actual);}
ck("all_twelve_actual196_residue_phases",rows.every((r,j)=>{const t=22+j;return r.mod9===phases[t].mod9&&r.mod99===phases[t].mod99&&norm(decl("matching_mod9_ages22_33").result).includes(r.n+"%9=orbit196"+t+"%9")&&norm(decl("matching_mod99_ages22_33").result).includes(r.n+"%99=orbit196"+t+"%99");}),rows.map((r,j)=>({age:22+j,mod9:r.mod9,mod99:r.mod99})));
ck("first_local_palindrome_exactly_eleven",rows.slice(0,11).every(r=>!r.pal)&&rows[11].pal&&norm(decl("first_palindrome_at_eleven").result)==="(∀k,k≤10→¬Palindrome(orbit"+R.A0.n+"k))∧Palindrome(orbit"+R.A0.n+"11)∧orbit"+R.A0.n+"10="+R.D.n+"∧orbit"+R.A0.n+"11="+R.P.n);
const future=decl("same_entire_future_from_S");
ck("same_entire_future_from_exact_two_ancestors",future.proof.includes("LychrelCertificates.orbit_add "+R.A0.n+" 2 k")&&future.proof.includes("have hS : orbit "+R.A0.n+" 2 = "+R.S.n)&&norm(future.result)==="∀k,orbit"+R.A0.n+"(k+2)=orbit"+R.S.n+"k");
const apis=[["foundation","iterPairs_representation",7],["foundation","canonical_admissible",4],["foundation","carry_congr_upto",4],["foundation","step_mod9",1],["foundation","orbit_mod11_eq_zero_of_six_le",4],["foundation","orbit_add",3],["prefix","canonical_columns_agree",7]];
ck("exact_foundation_and_prefix_api_arities",apis.every(([key,n,a])=>theorem(input[key].body,n).names.length===a),apis);
ck("selected_evidence_and_rejected_family_scope",rows.every((r,j)=>r.n===input.selected_rows[j].n&&JSON.stringify(r.q)===JSON.stringify(input.selected_rows[j].columns))&&R.S.q.slice(0,7).join()==="5,7,4,11,18,2,5"&&R.S.q.slice(0,7).join()!=="5,7,4,11,13,12,0");
return {schema:"p196.author-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",native_invocations:0,source:input.source.git_blob,audit:input.audit.git_blob,checks,passed:checks.filter(x=>x.pass).length,total:checks.length};
}
