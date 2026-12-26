/* Independent source/interface verification for the two incoming-prefix compositions.
No Lean execution, scalar enumeration, provider access, or mathematical acceptance.
Call verifyTwoIncoming(bundle), supplying the exact UTF-8 strings named below. */
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


function verifyTwoIncoming(B) {
  const checks = [];
  const check = (name, ok, detail) => { checks.push({name,pass:!!ok,detail}); if(!ok) throw new Error(name); };
  const eq = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const count = (s,t) => s.split(t).length-1;
  const imports = s => [...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  const prints = s => [...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  const publicNames = s => [...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  const header = (s,n) => {const m=new RegExp("(^|\\n)(?:private )?theorem "+n+"\\b").exec(s);if(!m) throw new Error("missing theorem "+n); const p=m.index+(m[1]?1:0), e=s.indexOf(" := by",p);if(e<0)throw new Error("missing proof boundary "+n);return s.slice(p,e);};
  const binders = h => {
    let p=h.indexOf("\n"), out=[];
    while(p<h.length) {
      while(/\s/.test(h[p]||"") && p<h.length)p++;
      if(h[p]!=="(")break;
      let q=p,depth=0;
      for(;q<h.length;q++){if(h[q]==="(")depth++;if(h[q]===")"&&--depth===0){q++;break;}}
      const g=h.slice(p+1,q-1);out.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));p=q;
    }
    return out;
  };
  const theoremBody = (s,n) => {
    const h=header(s,n), p=s.indexOf(h)+h.length+7;
    const rest=s.slice(p), m=/\n(?:private theorem |theorem |#print axioms |end )/.exec(rest);
    return rest.slice(0,m?m.index:rest.length);
  };
  const expectedPins={
    index:"908bae3edf9221d4e684aabb1969d587de00d219",
    generic:"ca3569b50059eb24e2c543789401f4b856d3da60",
    numeric:"da81bfe3a0f3da19ba5e3c6ec7bf92eca7ca900f",
    genericApi:"96a4389dad7da34a2e5d84fba01cd7539d7833cc",
    genericAudit:"476b717481b5938ec6aa83e072c1662c19e3f6e1",
    numericApi:"1acd08fc7b1964c2f32d6e25807167b3e6153aa6",
    numericAudit:"26d970a35f59df5e953ead316140e231c37d9747",
    inverse:"645441206514e8b9e3a0e7280d505be5950a361f",
    notes:"da41d12800513cd81a6948d3f8067701874a16f9",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
    outerTen:"f04e9e2f4765d95b7999527cb6730768a964c6d7",
    nongrowth:"a849abb68883fcfdbffe8eeaeab12959676f1408",
    fiveTwo:"25137efc804f29b5b1fdb1571764fd975dac8db3"
  };
  check("all thirteen immutable input identities",Object.entries(expectedPins).every(([k,v])=>git(B[k])===v),Object.entries(expectedPins).map(([k,v])=>({role:k,git:v,bytes:bytes(B[k]).length})));
  const idx=JSON.parse(B.index), inv=JSON.parse(B.inverse), apis=[JSON.parse(B.genericApi),JSON.parse(B.numericApi)];
  const modules=idx.files.map(x=>x.module);
  check("two source-only modules and six endpoint arities",idx.public_count===6&&eq(idx.explicit_arguments,[9,9,11,11,11,11])&&idx.native==="PENDING"&&idx.original196==="UNRESOLVED",idx.explicit_arguments);
  check("exact direct import DAG",eq(imports(B.generic),idx.pending_prerequisites.map(x=>x.module))&&eq(imports(B.numeric),[modules[0]]),{generic:imports(B.generic),numeric:imports(B.numeric)});
  check("source namespaces and endings",modules.every((m,i)=>{const s=i?B.numeric:B.generic;return count(s,"namespace "+m+"\n")===1&&s.endsWith("end "+m+"\n");}),modules);
  check("only ordinary declarations with fixed elaboration settings",[B.generic,B.numeric].every(s=>s.includes("set_option autoImplicit false\nset_option Elab.async false")&&!/\b(?:sorry|admit|native_decide|unsafe|elab|run_tac)\b/.test(s)&&!/^\s*axiom\b/m.test(s)),{private_transport_count:count(B.numeric,"private theorem ")});
  const endpoints=[];
  for(let i=0;i<2;i++){
    const api=apis[i],s=i?B.numeric:B.generic,a=i?B.numericAudit:B.genericAudit,f=idx.files[i];
    check("module "+i+" API identities and dependencies",api.module===f.module&&api.source_git_blob===f.source&&eq(api.direct_dependencies,i?[{module:modules[0],source:idx.files[0].source}]:idx.pending_prerequisites),api.direct_dependencies);
    check("module "+i+" exact public endpoint inventory",eq(publicNames(s),api.endpoints.map(e=>e.name)),publicNames(s));
    check("module "+i+" complete source headers and unspecialized imported examples",api.endpoints.every(e=>{
      const h=header(s,e.name), names=binders(h);
      endpoints.push({module:api.module,name:e.name,arguments:names,arity:names.length,header_git:git(h)});
      const block="example"+h.slice(h.indexOf("\n"))+" := by\n  exact "+e.fully_qualified_name+" "+names.join(" ");
      return h===e.full_source_header&&names.length===e.explicit_argument_count&&count(a,block)===1&&count(s,h+" := by")===1;
    }),api.endpoints.map(e=>({name:e.name,arity:e.explicit_argument_count})));
    check("module "+i+" audit scope, import and all axiom-print names",eq(imports(a),[api.module])&&eq(prints(s),api.endpoints.map(e=>e.name))&&eq(prints(a),api.endpoints.map(e=>e.fully_qualified_name))&&(a.match(/^example$/gm)||[]).length===api.endpoints.length,prints(a));
  }
  check("all six audit arities independently counted",eq(endpoints.map(e=>e.arity),[9,9,11,11,11,11]),endpoints);
  const byPin=new Map(Object.entries(expectedPins).map(([k,p])=>[p,B[k]]));
  const invRecords=inv.files.map(f=>{
    const from=f.before,to=f.after,raw=byPin.get(f.sha);
    const forward=from.slice(0,0)+to+from.slice(from.length);
    const restored=forward.slice(0,0)+from+forward.slice(to.length);
    return {kind:f.kind,module:f.module,sha:f.sha,before_git:git(from),after_git:git(to),bytes:bytes(to).length,forward:forward===raw,inverse:restored===from,empty_before:from===""};
  });
  check("six complete source/API/audit creation pairs",inv.files.length===6&&invRecords.every(f=>f.forward&&f.inverse&&f.empty_before&&f.after_git===f.sha),invRecords);
  check("creation inverse exactly covers both three-file source packets",eq(inv.files.map(f=>[f.module,f.kind,f.sha]),idx.files.flatMap(f=>[[f.module,"source",f.source],[f.module,"api",f.api],[f.module,"audit",f.full_imported_audit]])),{files:6});
  const depHeaders={
    growingTen:header(B.outerTen,"growing_ten_five_zero_impossible"),
    growingFive:header(B.fiveTwo,"growing_five_two_impossible"),
    ngForce:header(B.nongrowth,"nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero"),
    ngReject:header(B.nongrowth,"nongrowing_five_two_ten_four_zero_impossible")
  };
  check("four pending scalar APIs and width guards",binders(depHeaders.growingTen).length===8&&depHeaders.growingTen.includes("(hV : 3 ≤ V)")&&binders(depHeaders.growingFive).length===7&&depHeaders.growingFive.includes("(hV : 2 ≤ V)")&&binders(depHeaders.ngForce).length===10&&binders(depHeaders.ngReject).length===10&&depHeaders.ngForce.includes("(hL : 5 ≤ L)")&&depHeaders.ngReject.includes("(hL : 5 ≤ L)"),depHeaders);
  check("both terminal clocks bounded from the actual admissible row",count(B.generic,"carry_bounded v V hv.2.2.1 V (Nat.le_refl V)")===2&&count(B.generic,"carry v V = 0 ∨ carry v V = 1 := by omega")===2,{clock_cases:[0,1]});
  check("both NG widths derived from nextWidth",count(B.generic,"simpa only [nextWidth, hNG, if_pos] using hW")===2,{derived_width:5});
  check("growing widths derived without stronger caller premises",count(B.generic,"simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW")===2&&B.generic.includes("have hV : 2 ≤ V")&&B.generic.includes("have hV : 3 ≤ V"),{actual_derived_lower_bound:4,called_bounds:[2,3]});
  check("one-step all-clock calls match four/five-column argument order",B.generic.includes("v V hv hV hNG h0 h1 h2 h3 h4")&&B.generic.includes("growing_five_two_impossible v V hv hV hG h0 h1"),{nongrowing:10,growing:7});
  check("forcing result preserves NG clock, exact input width and all five coefficients",apis[0].endpoints[1].full_source_header.endsWith("carry v V = 0 ∧ 5 ≤ V ∧\n      v 0 = 5 ∧ v 1 = 2 ∧ v 2 = 10 ∧ v 3 = 4 ∧ v 4 = 0")&&B.generic.includes("⟨hNG, hV,\n      nongrowing_ten_five_zero_nine_zero_forces_five_two_ten_four_zero")&&B.generic.includes("(growing_ten_five_zero_impossible v V hv hV hG h0 h1 h2)"),{forced_prefix:[5,2,10,4,0]});
  check("Foundation carry, width and canonical bridges have the used signatures",B.foundation.includes("if carry q L = 0 then L else L + 1")&&B.foundation.includes("∀ i, i ≤ L → carry q i ≤ 1")&&B.foundation.includes("(hc : Canonical n d L) : Admissible L (columnSum d L)"),{foundation:expectedPins.foundation});
  check("canonical predecessor is internally constructed",B.numeric.includes("obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn")&&B.numeric.includes("n a (columnSum a V) V ha (fun _ _ => rfl)"),{no_predecessor_premise:true});
  check("representation_next full finite canonical output is used",B.foundation.includes("∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧\n      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i")&&B.numeric.includes("obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next"),{finite_join:true});
  check("decimalLength comparison yields the actual target width",B.foundation.includes("(hc : Canonical n d L) : decimalLength n = L")&&B.numeric.includes("(step n) e (nextWidth (columnSum a V) V) he).symm.trans")&&B.numeric.includes("(DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)")&&B.numeric.includes("rw [hW] at he hrep"),{orientation:"nextWidth = decimalLength(step n) = L"});
  check("same value and same width pair-sum bridge uses the supplied target digits",B.foundation.includes("Lychrel196.step n = Lychrel196.step m ↔\n      ∀ i, i < L → columnSum d L i = columnSum e L i")&&B.numeric.includes("(ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he).mp rfl")&&B.numeric.includes("exact (hsame i hi).trans (hrep i hi)"),{same_numeric_value:"step n",all_target_columns:true});
  check("numeric one-step canonical admissibility and output width use the exact predecessor",B.numeric.includes("NormalizationBridge.canonical_admissible n a V ha")&&B.numeric.includes("all_clock_five_two_ten_four_zero_impossible (columnSum a V) V hv")&&count(B.numeric,"(by simpa only [hW] using hL)")===2,{width_guard:5});
  check("both numeric transports preserve all five target equalities",Array.from({length:5},(_,i)=>count(B.numeric,"((hjoin "+i+" (by omega)).symm.trans h"+i+")")===2).every(Boolean),{indices:[0,1,2,3,4]});
  check("step positivity is an accepted canonical-orbit consequence",B.foundation.includes("theorem orbit_positive (n : Nat) (hn : 0 < n) (k : Nat) :\n    0 < Lychrel196.orbit n k")&&B.numeric.includes("(DecimalDigits.orbit_positive n hn 1)"),{index:1});
  check("two-step source is canonical step n and preserves width/coefficients",B.numeric.includes("canonical_step_pair_transport (step n) d L hn' hd")&&B.numeric.includes("obtain ⟨_, hV, ha0, ha1, ha2, ha3, ha4⟩")&&B.numeric.includes("n a V hn ha hV ha0 ha1 ha2 ha3 ha4"),{prior_value:"step n",source_value:"n"});
  const actual1=theoremBody(B.numeric,"actual196_five_two_ten_four_zero_impossible"), actual2=theoremBody(B.numeric,"actual196_ten_five_zero_nine_zero_impossible");
  check("one-step actual196 theorem uses only the stated age >= 1",apis[1].endpoints[2].full_source_header.includes("(hk : 1 ≤ k)")&&count(actual1,"cases k with")===1&&actual1.includes("(orbit 196 k) d L hn hd' hL h0 h1 h2 h3 h4"),{excluded_base_case:0});
  check("two-step actual196 theorem uses only the stated age >= 2",apis[1].endpoints[3].full_source_header.includes("(hk : 2 ≤ k)")&&count(actual2,"cases k with")===2&&actual2.includes("Canonical (step (step (orbit 196 k))) d L"),{excluded_base_cases:[0,1]});
  check("actual numeric positivity is internal",count(B.numeric,"DecimalDigits.orbit_positive 196 (by decide) k")===2&&!apis[1].endpoints.slice(2).some(e=>e.full_source_header.includes("hn :")), {seed:196});
  check("actual time transport uses the exact orbit recursion",B.foundation.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)")&&count(B.numeric,"simpa only [Lychrel196.orbit] using hd")===2,{recursion_preserved:true});
  check("no extra ancestry, residue, palindrome or finite-table premise",endpoints.every(e=>eq(e.arguments,e.arity===9?["v","V","hv","hW","h0","h1","h2","h3","h4"]:e.name.startsWith("actual196")?["k","d","L","hk","hd","hL","h0","h1","h2","h3","h4"]:["n","d","L","hn","hd","hL","h0","h1","h2","h3","h4"])),{public_argument_total:62});
  check("pending boundaries remain explicit and no acceptance inferred",idx.pending_prerequisites.length===3&&[B.generic,B.numeric].every(s=>s.includes("SOURCE_ONLY_NATIVE_PENDING."))&&apis.every(a=>a.status==="SOURCE_ONLY_NATIVE_PENDING")&&B.notes.includes("All three incoming-prefix dependencies"),{pending_sources:5,accepted_foundation_only:true});
  return {schema:"p196-two-incoming-composition-independent-mechanical-v1",status:"ALL_SOURCE_INTERFACE_CHECKS_PASS",checker_scope:"No Lean execution or scalar revalidation.",checks,pass_count:checks.length,endpoint_records:endpoints,inverse_records:invRecords,dependency_headers:depHeaders};
}
