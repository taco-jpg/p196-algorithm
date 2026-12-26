
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}return a;}
function sha1(bytes){const a=bytes.slice(),l=a.length; a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(l/0x20000000),lo=(l*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;const rol=(n,b)=>(n<<b)|(n>>>(32-b));for(let z=0;z<a.length;z+=64){const w=new Int32Array(80);for(let i=0;i<16;i++)w[i]=(a[z+4*i]<<24)|(a[z+4*i+1]<<16)|(a[z+4*i+2]<<8)|a[z+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let A=h0,B=h1,C=h2,D=h3,E=h4;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|((~B)&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;}return[h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function gitBlob(s){const b=utf8(s);return sha1(utf8("blob "+b.length+"\0").concat(b));}


function verifySameFourthPeer(packet) {
  const {input, author_verifier, author_result} = packet;
  const checks=[];
  function check(name, condition, evidence) {
    if(!condition) throw Error("Independent review failed: "+name);
    checks.push({name,status:"PASS",...(evidence===undefined?{}:{evidence})});
  }
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,x)=>s.split(x).length-1;
  const source=input.rows[2].body;
  const parentModule="P196.Actual196NongrowthAdjacency.ZeroGapActualTenFiveNineNineFourIncomingReturn";
  const parent=input.closure_sources[parentModule];
  const def=(s,n)=>{const at=s.indexOf("def "+n+" ");if(at<0)throw Error(n);const end=s.indexOf("\n\n",at);return s.slice(at,end<0?s.length:end);};
  const header=(s,n)=>{const m=new RegExp("^theorem "+n+"\\b","m").exec(s);if(!m)throw Error(n);const end=s.indexOf(" := by",m.index);if(end<0)throw Error(n+" boundary");return s.slice(m.index,end);};
  const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  function topParts(s,token){
    const out=[];let r=0,b=0,a=0,start=0;
    for(let i=0;i<s.length;i++){
      if(s[i]==="(")r++;if(s[i]===")")r--;if(s[i]==="[")b++;if(s[i]==="]")b--;
      if(s[i]==="⟨")a++;if(s[i]==="⟩")a--;
      if(r===0&&b===0&&a===0&&s.startsWith(token,i)){out.push(s.slice(start,i).trim());start=i+token.length;i+=token.length-1;}
    }out.push(s.slice(start).trim());return out;
  }
  function applyPair(p){
    let s=p.before;
    if(gitBlob(s)!==p.before_git_blob)throw Error("Whole before pin");
    for(const st of p.stages){
      if(gitBlob(s)!==st.before_git_blob||st.occurrences!==st.positions.length)throw Error("Stage before");
      for(const at of [...st.positions].reverse()){
        if(s.slice(at,at+st.old_text.length)!==st.old_text)throw Error("Forward literal");
        s=s.slice(0,at)+st.new_text+s.slice(at+st.old_text.length);
      }if(gitBlob(s)!==st.after_git_blob)throw Error("Stage after");
    }
    if(s!==p.after||gitBlob(s)!==p.after_git_blob)throw Error("Whole after pin");
    for(const st of [...p.stages].reverse()){
      const diff=st.new_text.length-st.old_text.length;
      for(const at of st.positions.map((x,i)=>x+i*diff).reverse()){
        if(s.slice(at,at+st.new_text.length)!==st.new_text)throw Error("Reverse literal");
        s=s.slice(0,at)+st.old_text+s.slice(at+st.new_text.length);
      }if(gitBlob(s)!==st.before_git_blob)throw Error("Inverse pin");
    }
    if(s!==p.before)throw Error("Whole inverse");
    return true;
  }
  const selected=[
    ["f696889c0ae88ae8a4151f8c43fd56eb51baee97","2e34038918bec210910ae88c1dd0dd20b0cd5854"],
    ["0aa8c6361c179905e00344cc80b6d650c582af43","a4c26df81bf167f5d5b434b02ebc0daa42e49e04"],
    ["4b4cc5bed550e858c74727d6c8747f81b7157e5c","f65e9da9d60b8ad0bfd0522357f6d97f6d8f0ad6"]
  ];
  check("Exactly three selected source rows",input.rows.length===3);
  input.rows.forEach((row,i)=>check("Exact source and audit "+row.key,
    gitBlob(row.body)===selected[i][0]&&gitBlob(row.audit)===selected[i][1]&&
    row.source_git_blob===selected[i][0]&&row.audit_git_blob===selected[i][1]&&
    utf8(row.body).length===row.source_bytes&&utf8(row.audit).length===row.audit_bytes));
  check("Original manager82 core proof unchanged",input.rows[0].body===input.original_supplier.core);
  check("Actual supplier changes only physical import",
    input.rows[1].body===input.original_supplier.actual.replace("import P196Research82.BWideCThreeTenThirteenEighteenCore\n","import P196.Research82.BWideCThreeTenThirteenEighteenCore\n"));
  check("Two supplier audits change only physical imports",
    input.rows[0].audit===input.original_supplier.core_audit.replace("import P196Research82.BWideCThreeTenThirteenEighteenCore\n","import P196.Research82.BWideCThreeTenThirteenEighteenCore\n")&&
    input.rows[1].audit===input.original_supplier.actual_audit.replace("import P196Research82.BWideCThreeTenThirteenEighteenActual\n","import P196.Research82.BWideCThreeTenThirteenEighteenActual\n"));
  const inv=input.inverse;
  const pairs=[...inv.import_transport_pairs,inv.parent_definition_pair,inv.parent_header_pair,...inv.creation_pairs];
  check("All eleven complete forward and inverse pairs",pairs.length===11&&pairs.every(applyPair));
  check("Exact thirteen stages and positions",pairs.reduce((n,p)=>n+p.stages.length,0)===13&&pairs.reduce((n,p)=>n+p.stages.reduce((a,s)=>a+s.positions.length,0),0)===13);
  check("Only three import-only supplier spans",inv.import_transport_pairs.length===3&&inv.import_transport_pairs.every(p=>p.stages.length===1&&p.stages[0].positions[0]===0&&p.stages[0].old_text.startsWith("import ")&&p.stages[0].new_text.startsWith("import ")));
  check("All six creations begin with empty bytes",inv.creation_pairs.length===6&&inv.creation_pairs.every(p=>p.before===""&&p.stages[0].positions[0]===0));
  const g=input.graph;
  check("Complete sixteen-node source closure",g.nodes.length===16&&new Set(g.topological_order).size===16&&Object.keys(input.closure_sources).length===16);
  check("Every source node has exact identity, imports and byte length",g.nodes.every(n=>{const s=input.closure_sources[n.module];return gitBlob(s)===n.git_blob&&utf8(s).length===n.bytes&&same(imports(s),n.imports);}));
  check("Twenty-one acyclic internal edges and Std only",g.nodes.reduce((n,r)=>n+r.imports.filter(x=>x!=="Std").length,0)===21&&g.nodes.every(n=>n.imports.every(x=>x==="Std"||(g.topological_order.indexOf(x)>=0&&g.topological_order.indexOf(x)<g.topological_order.indexOf(n.module)))));
  check("Accepted239 parent sources remain selected",gitBlob(parent)==="aa9491c08507011e66ab3bc598e81cdfc8b4dfde"&&gitBlob(input.closure_sources["P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn"])==="b5d408f8a0363e0c9214bf73bd27c507666208b2"&&gitBlob(input.closure_sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"])==="5207a3b59edc247497c92b80195729de356335ed");
  const api=input.api,types=input.types;
  check("Full endpoint arities remain 5/7/6/10",same(api.endpoints.map(e=>e.argument_count),[5,7,6,10]));
  for(const e of api.endpoints){
    const row=input.rows.find(r=>r.module===e.physical_module),name=e.declaration.split(".").at(-1);
    const h=header(row.body,name),auditHeader=h.replace("theorem "+name,"example");
    const normalize=s=>s.replace(/\s+/g," ").trim();
    check("Complete header, result and imported audit "+name,
      h===e.header&&e.proof_boundary===h+" := by"&&count(row.body,h+" := by")===1&&
      [...row.audit.matchAll(/^example\b[\s\S]*? := by/gm)].some(m=>normalize(m[0])===normalize(auditHeader+" := by"))&&
      row.audit.includes("exact "+e.declaration+"\n    "+e.explicit_arguments.join(" "))&&
      types.endpoints.some(t=>t.declaration===e.declaration&&t.header===h&&t.result===e.result&&same(t.explicit_arguments,e.explicit_arguments)));
  }
  check("Private supplier print stays distinct from public selection",input.rows[1].body.includes("#print axioms previous_columns")&&api.endpoints.every(e=>!e.declaration.endsWith(".previous_columns")));
  const oldDef=def(parent,"CanonicalFourIncomingReturn"),newDef=def(source,"CanonicalFourIncomingPositiveReturn"),cond=def(source,"PositiveOldestFourthReturn");
  check("Both complete support definitions are nonempty and exact",Object.values(api.support_definitions).every(s=>s.length>100&&count(source,s)===1)&&same(api.support_definitions,types.support_definitions));
  check("Complete parent definition is retained literally",newDef===oldDef.replace("def CanonicalFourIncomingReturn","def CanonicalFourIncomingPositiveReturn")+" ∧\n    PositiveOldestFourthReturn (columnSum a A) (columnSum b B) (columnSum v V) A V");
  const oldFields=topParts(oldDef.slice(oldDef.indexOf(",\n")+2),"∧"),newFields=topParts(newDef.slice(newDef.indexOf(",\n")+2),"∧");
  check("All eight witnesses and eighteen old fields stay in order",newDef.includes("∃ a A b B c C v V,")&&oldFields.length===18&&newFields.length===19&&same(oldFields,newFields.slice(0,18)));
  const guard=topParts(cond.split("Prop :=\n")[1],"→");
  check("Three branch guards remain explicit",same(guard.slice(0,3),["carry a A = 0","b 2 = 6","b 3 = 17"])&&guard.length===4);
  const expected=["4 ≤ V","v 0 = 10","v 1 = 4","v 2 = 18","v 3 = 9","carry v V = 1","carry v 1 = 1","carry v 2 = 0","carry v 3 = 1","carry v 4 = 1","carry v (V-1) = 0","carry v (V-2) = 1","carry v (V-3) = 0","carry v (V-4) = 0"];
  check("All fourteen returned correlated facts are exact",same(topParts(guard[3],"∧"),expected));
  check("Original full10 caller unchanged",header(source,"actual196_ten_five_nine_nine_positive_oldest_return")===header(parent,"actual196_ten_five_nine_nine_return").replace("theorem actual196_ten_five_nine_nine_return","theorem actual196_ten_five_nine_nine_positive_oldest_return").replace("CanonicalFourIncomingReturn","CanonicalFourIncomingPositiveReturn"));
  check("Parent call uses the same supplied k,d,L",source.includes("have hparent := actual196_ten_five_nine_nine_return\n    k d L hk hd hL h0 h1 h2 h3"));
  check("Returned constructor retains the same twenty-six old bindings",source.includes("exact ⟨a, A, b, B, c, C, v, V, ha, hb, hc, hv,\n    haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb,\n    hVC, hvc, hprior, hreturnRetained, hpositive⟩"));
  check("Nearest-growing arm is retained behind the new implication",source.includes("have hreturnRetained := hreturn")&&source.includes("intro haNG hb2 hb3")&&source.includes("have haG : carry (columnSum a A) A = 1 := hg.1\n      omega"));
  check("Only b2=6 branch reaches new supplier",["h94","h99","h96"].every(n=>source.includes("have hwrong : columnSum b B 2 = 9 := "+n+".1\n          omega"))&&source.includes("obtain ⟨_, _, _, _, _, _, _, _, hlast⟩ := h617"));
  check("Positive time is derived on the same canonical oldest row",source.includes("positive_oldest_head\n        (k-4) V C v (columnSum c C) hv hclock holdest")&&source.includes("(hd : Canonical (orbit 196 s) d V)")&&source.includes("have hs : 0 < s := by"));
  check("Positivity uses a public accepted Foundation interface",input.closure_sources["P196.Foundations.LychrelDigitSums"].includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L := by")&&source.includes("DecimalQuantitativeMass.decimalLength_of_canonical\n        (orbit 196 s) d V hd"));
  check("Zero-time contradiction uses only 196 width three",source.includes("change DecimalQuantitativeMass.decimalLength 196 = V at hlength")&&source.includes("have hinitial : DecimalQuantitativeMass.decimalLength 196 = 3 := by decide")&&String(196).length===3&&source.includes("have hV : 4 ≤ V := hclock.1\n      omega"));
  check("Actual supplier receives same digits and exact positive time",source.includes("P196Research82.BWideCThreeTenThirteenEighteenActual.actual_ten_thirteen_eighteen_false\n        s V d hs hV hd hp"));
  check("Paired prefix is transported without a new representative",source.includes("change [columnSum d V 0, columnSum d V 1, columnSum d V 2] =\n        [10,13,18]")&&source.includes("rw [hv0, hthirteen.1, htail.1]")&&!source.includes("canonical_exists")&&!source.includes("representation_next"));
  check("Clock head alternative retains both associated cuts",source.includes("rcases hhead with hfour | hthirteen\n  · exact hfour")&&source.includes("hhead.2.1, hvl3, hvl4, hhead.2.2, hvh2, hvh3, hvh4"));
  check("No new raw proof or kernel escape",!/\b(?:sorry|admit|native_decide|unsafe|implemented_by|run_elab|run_cmd)\b|#eval|^axiom\s/m.test(source)&&!source.includes("previous_columns"));
  check("Only the new full10 endpoint is exported",[...source.matchAll(/^theorem\s+/gm)].length===1&&[...source.matchAll(/^#print axioms\s+/gm)].length===1);
  check("Source-only status and no occurrence claim",api.status==="SOURCE_ONLY_NATIVE_PENDING"&&g.proof_custody.attachment==="SOURCE_ONLY_NATIVE_PENDING");
  const reproduced=Function(author_verifier)()(input);
  check("Complete author133 reproduces byte exactly",same(reproduced,author_result)&&reproduced.checks_passed===133);
  return {schema:"p196-same-positive-fourth-return-independent-review-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,scope:{new_endpoint_arguments:10,parent_fields_retained:18,new_conditional_fields:14,same_witnesses:8,source_nodes:16,internal_import_edges:21,full_inverse_pairs:11,inverse_stages:13,inverse_positions:13,author_checks_reproduced:133,source_correction:false,native_execution:false,new_census:false,provider_acquisition:false,branch_ref_mutation:false},limitations:["Lean elaboration and kernel acceptance were not run.","The reused manager82 supplier remains source-only in this packet.","The new conclusion is conditional on the preserved nearest-nongrowing b2=6,b3=17 branch."]};
}
return verifySameFourthPeer;
