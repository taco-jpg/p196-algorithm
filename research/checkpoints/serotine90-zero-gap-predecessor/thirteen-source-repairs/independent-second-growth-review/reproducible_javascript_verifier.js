
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function verifySecondGrowthRepair(input, helpers) {
  const {gitBlob:sha,utf8}=helpers;
  const checks=[];
  const check=(name,passed,evidence={})=>{
    checks.push({name,passed:!!passed,evidence});
    if(!passed)throw new Error("FAIL: "+name);
  };
  const count=(s,n)=>s.split(n).length-1;
  const {source,baseline:before,inverse:d,api,audit,pins}=input;
  function declarations(s){
    const m=[...s.matchAll(/^(private )?theorem ([A-Za-z0-9_]+)\b/gm)];
    return m.map((v,i)=>{
      const end=i+1<m.length?m[i+1].index:s.indexOf("\n#print",v.index);
      const text=s.slice(v.index,end<0?s.length:end).trimEnd();
      return {name:v[2],private:!!v[1],text,header:text.slice(0,text.indexOf(" := by")),start:v.index};
    });
  }
  function explicitNames(header){
    const names=[];let depth=0,start=-1;
    for(let i=header.indexOf("\n");i<header.length;i++){
      const c=header[i];
      if(c==="("){if(depth===0)start=i;depth++;}
      else if(c===")"){
        depth--;
        if(depth===0){
          const block=header.slice(start+1,i), colon=block.indexOf(":");
          if(colon>=0){
            const part=block.slice(0,colon).trim();
            if(/^[A-Za-z][A-Za-z0-9_ ]*$/.test(part))names.push(...part.split(/\s+/));
          }
        }
      }
      if(depth===0&&c===":")break;
    }
    return names;
  }
  const od=declarations(before),nd=declarations(source);
  const old=Object.fromEntries(od.map(x=>[x.name,x])),now=Object.fromEntries(nd.map(x=>[x.name,x]));
  check("immutable baseline and repaired Git identities",sha(before)===pins.baseline&&sha(source)===pins.source,
    {before:sha(before),after:sha(source),before_bytes:utf8(before).length,after_bytes:utf8(source).length});
  check("inverse contains both exact complete files",d.before===before&&d.after===source&&d.before_git_blob===pins.baseline&&d.after_git_blob===pins.source);
  check("exactly four ordered repair stages",d.stages.length===4,{stages:d.stages.map(s=>s.label)});
  let forward=before;const forwardIds=[];
  for(let i=0;i<d.stages.length;i++){
    const s=d.stages[i];
    check("forward stage "+(i+1)+" exact span and intermediate identity",
      sha(forward)===s.before_git_blob&&forward.slice(s.position,s.position+s.from.length)===s.from,
      {position:s.position,from_chars:s.from.length,to_chars:s.to.length,before:s.before_git_blob});
    forward=forward.slice(0,s.position)+s.to+forward.slice(s.position+s.from.length);
    if(sha(forward)!==s.after_git_blob)throw new Error("Forward intermediate "+i);
    forwardIds.push(sha(forward));
  }
  check("full forward result is byte-exact",forward===source,{intermediates:forwardIds});
  let reverse=source;const inverseIds=[];
  for(let i=d.stages.length-1;i>=0;i--){
    const s=d.stages[i];
    if(sha(reverse)!==s.after_git_blob||reverse.slice(s.position,s.position+s.to.length)!==s.to)throw new Error("Inverse span "+i);
    reverse=reverse.slice(0,s.position)+s.from+reverse.slice(s.position+s.to.length);
    if(sha(reverse)!==s.before_git_blob)throw new Error("Inverse intermediate "+i);
    inverseIds.push(sha(reverse));
  }
  check("full inverse recovers every original byte",reverse===before,{intermediates:inverseIds});
  check("sole accepted Foundation import unchanged",
    JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(before.match(/^import .+$/gm))&&
    source.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
  check("namespace, options and source prefix unchanged",source.slice(0,nd[0].start)===before.slice(0,od[0].start));
  check("all original axiom-print requests and final closure unchanged",source.slice(source.indexOf("\n#print"))===before.slice(before.indexOf("\n#print")));
  check("no unsafe proof or elaborator escapes",!/\b(?:sorry|admit|axiom|unsafe|native_decide|elab|run_tac|implemented_by)\b/.test(source));
  check("exactly two new private scalar lemmas",
    nd.length===od.length+2&&nd.filter(x=>!old[x.name]).map(x=>x.name).join("|")==="eleven_delay_emission_bound|eight_delay_zero"&&
    now.eleven_delay_emission_bound.private&&now.eight_delay_zero.private);
  check("both physical cell helpers remain byte-exact",now.ng_cell.text===old.ng_cell.text&&now.g_cell.text===old.g_cell.text,
    {ng_cell:sha(now.ng_cell.text),g_cell:sha(now.g_cell.text)});
  check("full prefix and fourteen-exclusion public proofs unchanged",
    now.second_growth_prefix.text===old.second_growth_prefix.text&&
    now.second_growth_fourteen_impossible.text===old.second_growth_fourteen_impossible.text);
  check("first-column private full type unchanged",now.first_column.header===old.first_column.header);
  const norm="  change carry s ((T+1)-1) ≤ 1 at hsH1B\n"+
    "  change carry r ((T+1)-1) ≤ 1 at hrH1B\n"+
    "  change carry a ((T+2)-1) ≤ 1 at haH1B\n";
  check("only fixed zero-column bound normalization",d.stages[0].to===norm+d.stages[0].from&&count(source,norm)===1,
    {old_index:"L-(0+1)",new_index:"L-1",basis:"0+1 definitionally reduces to 1"});
  check("first-column body has only normalized bounds and scalar call",
    now.first_column.text===old.first_column.text.replace(d.stages[0].from,d.stages[0].to).replace(d.stages[2].from,d.stages[2].to));
  check("eleven-exclusion body has only one scalar call change",
    now.second_growth_eleven_impossible.text===old.second_growth_eleven_impossible.text.replace(d.stages[3].from,d.stages[3].to));
  check("public names and visibility unchanged",
    JSON.stringify(od.filter(x=>!x.private).map(x=>x.name))===JSON.stringify(nd.filter(x=>!x.private).map(x=>x.name)));
  const eps=api.endpoints;
  check("API source and accepted dependency identity exact",
    api.source_blob===pins.source&&api.source_utf8_bytes===utf8(source).length&&api.direct_dependencies.length===1&&
    api.direct_dependencies[0].module==="P196.Foundations.LychrelDigitSums"&&
    api.direct_dependencies[0].source_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("all three full public headers match baseline and API exactly",
    eps.length===3&&eps.every(e=>now[e.name].header===old[e.name].header&&now[e.name].header===e.full_source_header),
    {headers:eps.map(e=>({name:e.name,git_blob:sha(e.full_source_header)}))});
  const parsed=eps.map(e=>({name:e.name,names:explicitNames(e.full_source_header)}));
  check("all 27/28/28 explicit argument lists remain unspecialized",
    parsed.every((r,i)=>JSON.stringify(r.names)===JSON.stringify(eps[i].explicit_arguments)&&r.names.length===eps[i].explicit_argument_count)&&
    parsed.map(r=>r.names.length).join(",")==="27,28,28",{parsed});
  const joins=["(ht : Admissible T t)","(hs : Admissible (T+1) s)","(hr : Admissible (T+1) r)",
    "(hq : Admissible (T+1) q)","(ha : Admissible (T+2) a)","(hb : Admissible (T+2) b)",
    "(hts : ∀ i, i < T+1 → nextColumns t T i = s i)","(hsr : ∀ i, i < T+1 → nextColumns s (T+1) i = r i)",
    "(hrq : ∀ i, i < T+1 → nextColumns r (T+1) i = q i)","(hqa : ∀ i, i < T+2 → nextColumns q (T+1) i = a i)",
    "(hab : ∀ i, i < T+2 → nextColumns a (T+2) i = b i)"];
  check("all six SAME admissible rows and five complete finite joins retained",eps.every(e=>joins.every(z=>e.full_source_header.includes(z))));
  const conditions=["(hT : 3 ≤ T)","(htG : carry t T = 1)","(hsNG : carry s (T+1) = 0)","(hrNG : carry r (T+1) = 0)",
    "(hqG : carry q (T+1) = 1)","(haNG : carry a (T+2) = 0)","t 0 = 11 ∧ s 0 = 2 ∧ r 0 = 5",
    "q 0 = 10 ∧ a 0 = 1 ∧ b 0 = 2","(hbOne : b 1 = 4)","(hbTwo : b 2 = 17)"];
  check("all original clocks, heads, lower width bound and alternatives retained",
    eps.every(e=>conditions.every(z=>e.full_source_header.includes(z)))&&
    eps[1].full_source_header.includes("(hbThree : b 3 = 14) : False")&&
    eps[2].full_source_header.includes("(hbThree : b 3 = 11) : False"));
  check("unchanged imported audit identity exact",sha(audit)===pins.audit,{sha:sha(audit),bytes:utf8(audit).length});
  check("all imported examples use exact full public header boundaries",
    eps.every(e=>count(audit,e.full_source_header.replace("theorem "+e.name,"example")+" := by")===1));
  check("all imported examples pass every original argument in order",
    eps.every(e=>audit.includes("  exact "+e.fully_qualified_name+"\n    "+e.explicit_arguments.join(" "))));
  check("all three unspecialized checks and complete axiom requests retained",
    eps.every(e=>count(audit,"#check @"+e.fully_qualified_name)===1&&count(audit,"#print axioms "+e.fully_qualified_name)===1)&&
    (audit.match(/^example$/gm)||[]).length===3);
  const scalar1=`private theorem eleven_delay_emission_bound
    (x c y : Nat) (hc : c ≤ 1)
    (he : y = (x+1)%10+(11+c)%10) : y ≤ 11 := by
  omega`;
  const scalar2=`private theorem eight_delay_zero
    (x c d : Nat) (hx : x ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1)
    (hb : c = (x+d)/10)
    (he : 8 = (x+0)%10+(8+c)%10) : x = 0 := by
  omega`;
  check("two scalar types and ordinary omega proofs exact",now.eleven_delay_emission_bound.text===scalar1&&now.eight_delay_zero.text===scalar2);
  const delay=[];
  for(let residue=0;residue<10;residue++)for(let c=0;c<=1;c++)delay.push({residue,c,y:((residue+1)%10)+((11+c)%10)});
  check("20 exact residue/carry checks establish eleven-delay bound",delay.length===20&&delay.every(x=>x.y<=11),
    {cases:delay,unbounded_x_basis:"The emission depends only on x modulo 10, and c is 0 or 1.",
      maxima_by_c:[0,1].map(c=>Math.max(...delay.filter(x=>x.c===c).map(x=>x.y)))});
  const zero=[];
  for(let x=0;x<=18;x++)for(let c=0;c<=1;c++)for(let z=0;z<=1;z++){
    const hb=c===Math.floor((x+z)/10),he=8===x%10+(8+c)%10;
    zero.push({x,c,d:z,hb,he,antecedent:hb&&he});
  }
  check("76 complete bounded scalar triples establish eight-delay zero",zero.length===76&&zero.every(x=>!x.antecedent||x.x===0),
    {satisfying:zero.filter(x=>x.antecedent),cases:zero});
  check("first scalar call keeps exact t1 and reflected carry",
    d.stages[2].to==="  have hsOneBound : s 1 ≤ 11 :=\n    eleven_delay_emission_bound (t 1) (carry t (T-1)) (s 1) htH1B htE1\n");
  check("first scalar equation and bound come from the same physical g_cell",
    now.first_column.text.includes("g_cell t T 1 ht htG (by decide) (by omega)")&&
    now.first_column.text.includes("rw [hts 1 (by omega), htL1, ht0] at htE1")&&
    now.first_column.text.includes("have htL1 : carry t 1 = 1 := by simp [carry, ht0]"),
    {binding:{x:"t 1",c:"carry t (T-1)",y:"s 1",hc:"htH1B",he:"htE1"},
      equation:"s 1 = (t 1+1)%10+(11+carry t (T-1))%10"});
  check("second scalar call keeps t2 and both actual reflected cuts",
    d.stages[3].to.includes("eight_delay_zero (t 2) (carry t (T-2))\n        (carry t (T-3)) ht2B htH2B htH3B htBack2 htE2"));
  check("second scalar arguments use only existing eight-branch facts",
    now.second_growth_eleven_impossible.text.includes("g_cell t T 2 ht htG (by decide) (by omega)")&&
    now.second_growth_eleven_impossible.text.includes("change carry t (T-3) ≤ 1 at htH3B")&&
    now.second_growth_eleven_impossible.text.includes("change carry t (T-2) = (t 2+carry t (T-3))/10 at htBack2")&&
    now.second_growth_eleven_impossible.text.includes("rw [hts 2 (by omega), hs2] at htE2")&&
    now.second_growth_eleven_impossible.text.includes("have htL2 : carry t 2 = 0 := by simp [carry, ht0, ht1]\n      rw [ht1, htL2] at htE2"),
    {binding:{x:"t 2",c:"carry t (T-2)",d:"carry t (T-3)",bounds:["ht2B","htH2B","htH3B"],equations:["htBack2","htE2"]}});
  check("small T=3 boundary remains the original SAME-s symmetry proof",
    now.second_growth_eleven_impossible.text.includes("by_cases hBig : 4 ≤ T")&&
    now.second_growth_eleven_impossible.text.includes("· have hTThree : T = 3 := by omega\n      have hSym := hs.2.2.2.1 3 (by omega)\n      have hidx : (T+1)-1-3 = 0 := by omega\n      rw [hidx, hs0] at hSym\n      omega"));
  check("second scalar call preserves the original disjunction and following branch",
    d.stages[3].to.startsWith("      exact Or.inl (eight_delay_zero")&&
    d.stages[3].to.endsWith("    · have htL2 : carry t 2 = 1 := by simp [carry, ht0, ht1]\n"));
  check("all outside-repair source bytes preserved",reverse===before&&forward===source);
  check("author index keeps native pending and no extra public premises",
    input.index.status==="SOURCE_ONLY_NATIVE_PENDING"&&input.index.native==="PENDING"&&
    input.index.new_public_premises===false&&input.index.census_rerun===false&&input.index.resource_increase===false);
  return {
    schema:"p196-second-growth194-repair-independent-mechanical-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    reviewer:"current_gaps",check_count:checks.length,passed:checks.filter(x=>x.passed).length,checks,pins,
    source_changes:{stages:4,new_private_lemmas:2,normalized_existing_bounds:3,
      existing_changed_bodies:["first_column","second_growth_eleven_impossible"],
      exact_existing_bodies:["ng_cell","g_cell","second_growth_prefix","second_growth_fourteen_impossible"]},
    public_arguments:parsed.map(x=>x.names.length),
    metadata_scope_note:"API.extension.old_declarations_unchanged belongs to the historical cda963-to-53bd extension. This review does not apply it to this repair: first_column and second_growth_eleven_impossible change exactly as verified.",
    action_limits:{native_execution:0,compiler_execution:0,proof_replay:0,original_log_acquisition:0,payload_acquisition:0,refs_changed:0,graph_or_state_census:0},
    limits:"Pure-JavaScript source comparisons and explicit local scalar checks do not establish Lean elaboration, kernel acceptance, or a successful native run."
  };
}
