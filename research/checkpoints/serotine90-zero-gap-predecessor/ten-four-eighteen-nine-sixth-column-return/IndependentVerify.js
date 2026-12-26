"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function independentlyVerifySixthColumn(I) {
  const checks=[];
  const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  function check(name,pass,detail=null){if(!pass)throw Error(name);checks.push({name,status:"PASS",detail});}
  function declaration(s,n){
    const m=new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m").exec(s);
    if(!m)throw Error("missing declaration "+n);
    const rest=s.slice(m.index),end=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(rest);
    return rest.slice(0,end?end.index:rest.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
  }
  function explicit(h){
    const out=[];let depth=0,begin=0;
    for(let i=0;i<h.length;i++){
      if(h[i]==="("){if(depth===0)begin=i+1;depth++;}
      if(h[i]===")"&&--depth===0){const b=h.slice(begin,i),k=b.indexOf(":");if(k>=0)out.push(...b.slice(0,k).trim().split(/\s+/));}
    }
    return out;
  }
  function rawPrefix(h){return h.slice(h.indexOf("\n"),h.indexOf(" :\n"));}
  const S=I.generic,C=I.control,A=I.api,T=I.types;
  check("selected_source_identities",git(S)==="32885609cf557582f50fb1f4a6770f9d04a38284"&&git(C)==="10c43612104c212b8f13d577a6d68b7f6c7e110a",{utf8:[utf8(S).length,utf8(C).length]});
  check("complete_API_and_type_identity",git(I.api_source)==="4b52449cb20663bc95e18c9aacfc880c3fd863fc"&&git(I.types_source)==="c09a2e5242ad0d5f20d31405817307626ac52250"&&same(JSON.parse(I.api_source),A)&&same(JSON.parse(I.types_source),T));
  check("literal_imported_audit_identities",git(I.generic_audit)==="149635228b70f6a9599638a937f85803cbc56d8a"&&git(I.control_audit)==="02f989d293ff8219fd568ffcba0ce56c68c49693");
  check("parent_and_Foundation_identities",git(I.parent)==="4975cb965943f3c305bd7b04fd1bb3029e382500"&&git(I.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2",{parent_status:"NATIVE_PENDING",Foundation:"Retained accepted public source"});
  check("inverse_record_identity",git(JSON.stringify(I.inverse,null,2)+"\n")==="0bfb08a44d6094719b8d825562f14352dcc7743c");
  let stageCount=0,positionCount=0;
  const inversePairs=[];
  for(const f of I.inverse.files){
    if(git(f.before)!==f.baseline_git_blob||git(f.after)!==f.selected_git_blob)throw Error("inverse endpoint "+f.filename);
    let value=f.before;
    for(const stage of f.stages){
      if(git(value)!==stage.before_git_blob)throw Error("stage before "+stage.name);
      const parts=[...stage.spans].sort((x,y)=>y.offset-x.offset);
      for(const part of parts){
        if(value.slice(part.offset,part.offset+part.before.length)!==part.before)throw Error("forward span");
        value=value.slice(0,part.offset)+part.after+value.slice(part.offset+part.before.length);
      }
      if(git(value)!==stage.after_git_blob)throw Error("stage after");
      stageCount++;positionCount+=parts.length;
    }
    if(value!==f.after)throw Error("whole forward");
    for(const stage of [...f.stages].reverse()){
      for(const part of [...stage.spans].sort((x,y)=>y.offset-x.offset)){
        const at=part.offset+stage.spans.filter(x=>x.offset<part.offset).reduce((n,x)=>n+x.after.length-x.before.length,0);
        if(value.slice(at,at+part.after.length)!==part.after)throw Error("reverse span");
        value=value.slice(0,at)+part.before+value.slice(at+part.after.length);
      }
      if(git(value)!==stage.before_git_blob)throw Error("inverse stage");
    }
    if(value!==f.before)throw Error("whole inverse");
    inversePairs.push({filename:f.filename,before:f.baseline_git_blob,after:f.selected_git_blob,stages:f.stages.length});
  }
  check("eight_full_inverse_pairs",inversePairs.length===8&&stageCount===9&&positionCount===9,{pairs:inversePairs,stages:stageCount,positions:positionCount});
  const expectedFiles={
    "ZeroGapTenFourEighteenNineSixthColumnReturn.lean":S,
    "ZeroGapTenFourEighteenNineFiniteControls.lean":C,
    "API.json":I.api_source,"PublicTypes.json":I.types_source,
    "GenericImportedAudit.lean.txt":I.generic_audit,
    "ControlImportedAudit.lean.txt":I.control_audit,
    "SpecifiedControlArithmetic.js":I.fixed_code,
    "SpecifiedControlData.json":I.fixed_data_source
  };
  check("all_inverse_outputs_are_selected_files",I.inverse.files.every(f=>f.after===expectedFiles[f.filename]));
  const cf=I.inverse.files.find(f=>f.filename.includes("FiniteControls"));
  const comment=cf.stages[1].spans[0];
  check("honest_comment_only_history",cf.stages.length===2&&comment.offset===634&&
    comment.before==="No native_decide, accepted proof replay or actual196 occurrence is used."&&
    comment.after==="No native evaluation, accepted proof replay or actual196 occurrence is used.");
  const E=A.endpoints,GE=E[0],CE=E.slice(1);
  check("exact_public_surface_23_0_0",same(E.map(e=>e.explicit_argument_count),[23,0,0])&&
    same(E.map(e=>e.output_top_level_conjuncts),[2,45,25])&&same(T.explicit_argument_counts,[23,0,0])&&same(T.full_output_counts,[2,45,25]));
  check("all_literal_source_boundaries",E.every((e,i)=>(i===0?S:C).split(e.full_public_type+" := by").length===2)&&same(T.types,E.map(e=>e.full_public_type)));
  check("unchanged_parent_input_telescope",rawPrefix(GE.full_public_type)===rawPrefix(I.parent_header)&&
    same(explicit(GE.full_public_type.slice(0,GE.full_public_type.indexOf(" :\n"))),GE.argument_order)&&GE.argument_order.length===23,GE.argument_order);
  check("entire_previous_result_retained",GE.full_public_type.includes("("+A.retained_prior_full_result+")")&&
    A.retained_prior_type===I.parent_header&&S.includes("have hRetained := hOld")&&S.includes("exact ⟨hRetained, hSplit⟩"));
  check("single_complete_parent_application",S.split("have hOld := four_incoming_ten_four_eighteen_nine_fifth_column_return").length===2&&
    S.includes("v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3"));
  check("exact_new_and_retained_definitions",Object.entries(A.full_support_definitions).every(([n,s])=>declaration(S,n)===s)&&
    same(A.retained_prior_support_definitions,I.parent_api.full_support_definitions)&&
    A.retained_raw_support_definitions===I.parent_api.retained_full_support_definitions);
  check("exact_local_identity_copy",declaration(S,"late_column_facts")===declaration(I.parent,"late_column_facts")&&
    declaration(S,"late_column_facts")===I.inverse.exact_reused_private_identity.source);
  const signatures=[
    "theorem carry_bounded (q : Nat → Nat) (L : Nat)",
    "theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)",
    "theorem folded_delay_update (q : Nat → Nat) (L i : Nat)",
    "theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)",
    "theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)",
    "theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)",
    "theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)"
  ];
  check("public_Foundation_interfaces_available",signatures.every(s=>I.foundation.includes(s)),signatures);
  check("actual_delayed_fifth_to_sixth_index",S.includes("folded_delay_update v V 4")&&S.includes("folded_emission_overflow v V 5")&&
    S.includes("change extended v V (V-5) = (v 4 + carry v (V-1-4)) % 10 at hd4")&&
    S.includes("have hi4 : V-1-4 = V-5 := by omega"));
  check("same_three_active_joins_and_inherited_widths",["hvc","hcb","hba"].every(x=>S.includes("have "+x+"5 := "+x+" 5 (by omega)"))&&
    GE.full_public_type.includes("11 ≤ C ∧ 10 ≤ V")&&A.retained_raw_support_definitions.includes("B = A ∧ C = B"));
  check("literal_low_and_high_quotients_normalized",[["a","A"],["b","B"],["c","C"],["v","V"]].every(([q,L])=>
    S.includes("change carry "+q+" 6 = ("+q+" 5 + carry "+q+" 5) / 10")&&
    S.includes("change ("+q+" 5 + carry "+q+" ("+L+"-6)) / 10 = carry "+q+" ("+L+"-5)")));
  check("oldest_branches_keep_actual_reflected_cuts",S.includes("rcases hrs with hr5 | hr5")&&
    A.full_support_definitions.OldestSixthNine.includes("(v 5 = 0 ∧ carry v 6 = 0 ∧ carry v (V-5) = 0)")&&
    A.full_support_definitions.OldestSixthNine.includes("carry v (V-5) = 1 ∧ carry v (V-6) = 1"));
  check("eight_arm_actual_parameter_formulas",A.full_support_definitions.SixthColumnSplit.includes("b 5 = 17 + carry c (C-6)")&&
    A.full_support_definitions.SixthColumnSplit.includes("a 5 = 14 + 2 * carry c (C-6) + carry b (B-6)")&&
    ["carry a (A-6) ≤ 1","carry b (B-6) ≤ 1","carry c (C-6) ≤ 1","carry v (V-6) ≤ 1"].every(x=>A.full_support_definitions.SixthColumnSplit.includes(x)));
  check("nine_arm_exact_six_cut_pattern",["a 5 = 9 ∧ b 5 = 9 ∧ c 5 = 9","carry a 6 = 0 ∧ carry b 6 = 0 ∧ carry c 6 = 1",
    "carry a (A-6) = 1 ∧ carry b (B-6) = 1 ∧ carry c (C-6) = 0"].every(x=>A.full_support_definitions.SixthColumnSplit.includes(x)));
  check("both_nongrowing_cells_preserve_delayed_indices",["b","c"].every(q=>S.includes("next_column_no_overflow "+q+" "))&&
    S.includes("have bIndex : B-1-5 = B-6 := by omega")&&S.includes("have cIndex : C-1-5 = C-6 := by omega")&&
    S.includes("rw [hba5, hbh5, hbl5, bIndex, Nat.add_zero] at be5")&&
    S.includes("rw [hcb5, hch5, hcl5, cIndex, Nat.add_zero] at ce5"));
  check("three_complete_imported_audits",E.every((e,i)=>{
    const au=i===0?I.generic_audit:I.control_audit;
    return au.includes(e.full_public_type.replace("theorem "+e.short_name,"example")+" := by")&&
      au.includes("#check @"+e.name)&&au.includes("exact "+e.short_name+(i===0?" "+e.argument_order.join(" "):""));
  }));
  check("all_control_definitions_match_API",Object.keys(A.control_support_definitions).length===10&&
    Object.entries(A.control_support_definitions).every(([n,s])=>declaration(C,n)===s));
  check("control_Foundation_only_and_complete_constructor_fields",same([...C.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&
    same(CE.map(e=>e.constructor_bindings.length),[45,25])&&CE.every(e=>e.constructor_bindings.every((x,i)=>x.position===i+1)&&
      C.includes("  exact ⟨"+e.constructor_bindings.map(x=>x.proof).join(",\n    ")+"⟩")));
  check("canonical_and_finite_join_bridges_are_full",C.includes("exact hDigits ⟨i, hi⟩")&&
    ["control","changed"].every(q=>declaration(C,q+"_full_join").includes("intro r i hi\n  exact hFinite r ⟨i, hi⟩"))&&
    C.includes("NormalizationBridge.canonical_admissible")&&C.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
  function digitsOf(n){const ds=[];do{ds.push(Number(n%10n));n/=10n;}while(n>0n);return ds;}
  function valueOf(ds){let v=0n;for(let i=ds.length-1;i>=0;i--)v=10n*v+BigInt(ds[i]);return v;}
  function reverseOf(n){let r=0n;do{r=10n*r+n%10n;n/=10n;}while(n>0n);return r;}
  function numerals(name){return [...declaration(C,name).matchAll(/\| ([0-4]) => (\d+)/g)].map(x=>BigInt(x[2]));}
  function tables(name){return [...declaration(C,name).matchAll(/\| ([0-4]) => \[ ([0-9, ]*) \]/g)].map(x=>x[2].split(",").map(y=>Number(y.trim())));}
  function history(prefix){
    const values=numerals(prefix+"Value"),literalDigits=tables(prefix+"Digits"),literalRows=tables(prefix+"Coefficients");
    if(values.length!==5||literalDigits.length!==5||literalRows.length!==5)throw Error("five literal rows");
    const records=[];let orbitValue=values[0];
    for(let r=0;r<5;r++){
      const n=values[r],digits=digitsOf(n),width=digits.length,coefficients=digits.map((x,k)=>x+digits[width-1-k]);
      const carries=[0];for(const coefficient of coefficients)carries.push(Math.floor((coefficient+carries[carries.length-1])/10));
      const canonical=valueOf(literalDigits[r])===n&&literalDigits[r].length===width&&literalDigits[r].every(x=>x>=0&&x<=9)&&literalDigits[r][width-1]>0&&same(digits,literalDigits[r]);
      const admissible=width>0&&coefficients[0]>0&&coefficients.every((x,k)=>x<=18&&x===coefficients[width-1-k]&&(k!==width-1-k||x%2===0));
      const clock=carries[width],nextWidth=width+(clock===0?0:1);
      const outputDigits=coefficients.map((x,k)=>(x+carries[k])%10);if(clock!==0)outputDigits.push(clock);
      const nextCoefficients=outputDigits.map((x,k)=>x+outputDigits[nextWidth-1-k]);
      records.push({time:r,value:n.toString(),width,digits,coefficients,carries,canonical,admissible,
        literal_coefficients_equal:same(coefficients,literalRows[r]),orbit_equal:orbitValue===n,
        clock,next_width:nextWidth,next_coefficients:nextCoefficients,output_value:valueOf(outputDigits).toString(),
        numeric_next:(n+reverseOf(n)).toString(),mod11:Number(n%11n),mod3:Number(n%3n)});
      orbitValue+=reverseOf(orbitValue);
    }
    const steps=records.slice(0,4).map((r,k)=>({
      time:k,numeric:r.numeric_next===records[k+1].value,
      width:r.next_width===records[k+1].width,
      full_join:same(r.next_coefficients,records[k+1].coefficients),
      actual_digits:r.output_value===records[k+1].value,
      clock:r.clock===(k===0?1:0)
    }));
    return {seed:values[0].toString(),records,steps,literal_values:values.map(String)};
  }
  const O=history("control"),N=history("changed"),or=O.records,nr=N.records;
  check("original_full_fixed_history",or.every(r=>r.canonical&&r.admissible&&r.literal_coefficients_equal&&r.orbit_equal)&&
    O.steps.every(x=>x.numeric&&x.width&&x.full_join&&x.actual_digits&&x.clock),{seed:O.seed,numerals:O.literal_values,widths:or.map(r=>r.width)});
  check("changed_full_fixed_history",nr.every(r=>r.canonical&&r.admissible&&r.literal_coefficients_equal&&r.orbit_equal)&&
    N.steps.every(x=>x.numeric&&x.width&&x.full_join&&x.actual_digits&&x.clock),{seed:N.seed,numerals:N.literal_values,widths:nr.map(r=>r.width)});
  function common(H,expected){
    const R=H.records,S=H.steps;
    return [...R.map((r,i)=>r.value===expected[i]),
      R.every(r=>r.canonical),R.every(r=>r.admissible),R.every((r,i)=>r.width===(i===0?13:14)),
      R.every(r=>r.orbit_equal),S.every(x=>x.numeric),R.every(r=>r.literal_coefficients_equal),
      S.every(x=>x.width),S.every(x=>x.full_join),S.every(x=>x.clock),R[0].width===13,R.slice(1).every(r=>r.width===14)];
  }
  const q=(R,r,k)=>R[r].coefficients[k],cut=(R,r,k)=>R[r].carries[k],hi=(R,r,k)=>cut(R,r,R[r].width-k);
  const originalFields=common(O,["1000900995549","10456891085550","16014910950951","31920812892012","52950634694925"]).concat([
    q(or,4,0)===10,q(or,4,1)===4,q(or,4,2)===18,q(or,4,3)===9,
    q(or,3,4)===9,q(or,2,4)===9,q(or,1,4)===14,
    cut(or,3,5)===0,cut(or,2,5)===0,cut(or,1,5)===1,
    hi(or,3,5)===1,hi(or,2,5)===1,hi(or,1,5)===0,
    q(or,0,4)===18,q(or,0,5)===9,q(or,1,5)===8,q(or,2,5)===18,q(or,3,5)===16,
    cut(or,0,6)===1,hi(or,0,5)===0,hi(or,0,6)===0,
    cut(or,1,6)===0,cut(or,2,6)===1,cut(or,3,6)===1,
    hi(or,1,6)===1,hi(or,2,6)===0,hi(or,3,6)===0,or[0].mod11===4,or[0].mod3===0]);
  const changedFields=common(N,["1000907995549","10456905085550","16014956050951","31920021992012","52949933994925"]).concat([
    BigInt(N.seed)===BigInt(O.seed)+7n*10n**6n,nr[0].mod11===0,nr[0].mod3===1,
    q(nr,4,0)===10,q(nr,4,1)===4,q(nr,4,2)===18,q(nr,4,3)===8,q(nr,4,3)!==9,hi(nr,3,4)===0]);
  check("all_45_and_25_declared_control_fields",originalFields.length===45&&changedFields.length===25&&
    originalFields.every(Boolean)&&changedFields.every(Boolean),{original:45,changed:25});
  const fieldRecords=CE.map((e,k)=>e.constructor_bindings.map((b,i)=>({position:i+1,type:b.type,verified:(k===0?originalFields:changedFields)[i]})));
  check("complete_independent_digit_pair_cut_counts",or.concat(nr).reduce((n,r)=>n+r.digits.length,0)===138&&
    or.concat(nr).reduce((n,r)=>n+r.carries.length,0)===148&&
    O.steps.concat(N.steps).length===8,{canonical_numerals:10,digit_cells:138,pair_cells:138,carry_entries:148,full_numeric_and_physical_edges:8,joined_coefficients:112});
  check("specified_modular_change_and_target_distinction",BigInt(N.seed)-BigInt(O.seed)===7000000n&&
    same(or[4].coefficients.slice(0,4),[10,4,18,9])&&same(nr[4].coefficients.slice(0,4),[10,4,18,8])&&
    or[0].mod11===4&&or[0].mod3===0&&nr[0].mod11===0&&nr[0].mod3===1,
    {original_residues:[4,0],changed_residues:[0,1],changed_target_fourth:8,changed_nearest_reflected_fourth:hi(nr,3,4)});
  check("original_realizes_eight_arm_actual_parameters",q(or,1,5)===8&&q(or,0,4)===18&&q(or,0,5)===9&&
    cut(or,0,6)===1&&hi(or,0,5)===0&&hi(or,0,6)===0&&cut(or,1,6)===0&&
    q(or,2,5)===17+hi(or,1,6)&&cut(or,2,6)===1&&
    q(or,3,5)===14+2*hi(or,1,6)+hi(or,2,6)&&cut(or,3,6)===1,
    {c5:8,b5:18,a5:16,actual_high6_a_b_c:[hi(or,3,6),hi(or,2,6),hi(or,1,6)]});
  check("generic_premises_hold_only_for_original_control",or.slice(0,4).every(r=>r.admissible)&&
    O.steps.every(r=>r.full_join&&r.width)&&or[4].width>=4&&same(or[4].coefficients.slice(0,4),[10,4,18,9])&&
    !same(nr[4].coefficients.slice(0,4),[10,4,18,9]));
  check("fixed_data_identity_and_external_agreement",git(I.fixed_data_source)==="832a096c0b98c415575573a94de730476cc15cfe"&&
    [O,N].every((H,k)=>H.records.every((r,i)=>{
      const d=(k===0?I.fixed_data.original:I.fixed_data.specified).states[i];
      return r.value===d.value&&same(r.digits,d.digits_lsf)&&same(r.coefficients,d.paired)&&same(r.carries,d.carries)&&r.mod11===d.mod11&&r.mod3===d.mod3;
    })));
  const clean=(S+"\n"+C).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("ordinary_source_and_same_resource_options",!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(clean)&&
    !/^\s*(?:axiom|constant|opaque|unsafe|elab)\b/m.test(clean)&&!/#eval\b/.test(clean)&&
    same([...S.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...I.parent.matchAll(/^set_option .+$/gm)].map(x=>x[0]))&&
    same([...C.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...I.parent.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
  check("exact_three_public_axiom_prints",same([...S.matchAll(/^#print axioms (\w+)/gm)].map(x=>x[1]),[GE.short_name])&&
    same([...C.matchAll(/^#print axioms (\w+)/gm)].map(x=>x[1]),CE.map(e=>e.short_name)));
  check("scope_is_source_only_and_two_fixed_inputs",A.native_status==="PENDING"&&A.compiler_invocations===0&&A.new_census_queries===0&&
    A.provider_acquisitions===0&&A.ref_changes===0&&I.fixed_data.search_performed===false&&
    A.fixed_calculations.stronger104189_control_survives===false);
  return {schema:"p196-sixth-column-independent-source-peer-v1",status:"PASS_SOURCE_ONLY",
    check_count:checks.length,checks,source_git_blobs:[git(S),git(C)],
    public_arguments:[23,0,0],public_output_fields:[2,45,25],
    full_inverse_files:inversePairs.length,inverse_stages:stageCount,inverse_positions:positionCount,
    fixed_arithmetic:{schema:"p196-sixth-column-independent-two-fixed-histories-v1",original:O,changed:N,field_records:fieldRecords},
    native_execution:false,candidate_search:false,new_scalar_census:0,actual196_claim:false};
}
