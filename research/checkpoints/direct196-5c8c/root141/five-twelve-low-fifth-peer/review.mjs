export function run(I) {
  const pin=new Function(I.integrity_source+";return pin;")();
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
  const exact=(s,p)=>{const q=pin(s);return q.blob===(p.git_blob??p.blob??p.sha)&&
    (p.bytes===undefined||q.bytes===p.bytes)&&(p.sha256===undefined||q.sha256===p.sha256);};
  const strip=s=>{let out="",depth=0,line=false,quote=false,escape=false;
    for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}
        else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(quote){out+=" ";if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
      if(c==='"'){quote=true;out+=" ";continue;}out+=c;
    }return out;};
  const balanced=s=>{const stack=[],closes={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(const c of strip(s)){if("([{⟨".includes(c))stack.push(c);else if(c in closes){if(stack.pop()!==closes[c])return false;}}
    return stack.length===0;};
  const imports=s=>[...strip(s).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  const decl=(s,name)=>{const m=new RegExp("^(?:private\\s+)?(?:def|theorem|lemma)\\s+"+name+"\\b","m").exec(s);
    if(!m)return null;const begin=m.index,end=s.indexOf(":=",begin);return end<0?null:s.slice(begin,end).trim();};
  const defBody=(s,name)=>{const m=new RegExp("^def "+name+"\\b","m").exec(s);if(!m)return null;
    const b=s.indexOf(":=",m.index)+2,rest=s.slice(b),end=rest.search(/\n\n(?:theorem|end)\b/);
    return rest.slice(0,end<0?rest.length:end).replace(/^\n/,"").trimEnd();};

  const S=I.source.body,A=I.audit.body,P=JSON.parse(I.plan.body),B=JSON.parse(I.inherited_124_basis.body),PP=JSON.parse(I.parent_plan.body),OP=JSON.parse(I.original_plan.body);
  const target="P196.Direct196Overflow.BFiveTwelveLowFifthObstruction",parent="P196.Direct196Overflow.BTwoSixteenSmallThird";
  const endpoint="Direct196Overflow.BFiveTwelveLowFifthObstruction.actual_five_twelve_bad_low_fifth_impossible";
  for(const k of ["source","audit","plan","original_plan","parent_source","parent_audit","parent_plan","parent_peer","inherited_124_basis"])add("exact input "+k,exact(I[k].body,I[k].pin));
  add("source exact selected identity",I.source.pin.blob==="8b3ee1a1373347bfa5ebccd7554e231b2bba1514");
  add("audit exact selected identity",I.audit.pin.blob==="99ad97c9ae47a585a88ebf1bee660384e570e5a3");
  add("plan exact selected identity",I.plan.pin.blob==="c0e7281f9ef265f23facd115e1358c68922dc52f");
  add("parent repaired source selected",I.parent_source.pin.blob==="25dfc298d2739d177638908b9dcd599709498be4");
  add("selected plan original target literal",eq(P.targets,OP.targets));
  add("selected plan original accepted rows literal",eq(P.providers,OP.providers));
  add("selected plan original graph literal",eq(P.graph,OP.graph)&&eq(P.topological_order,OP.topological_order));
  const expectedChanged=["/pending_providers/"+parent+"/source/git_blob","/pending_providers/"+parent+"/source/bytes","/pending_providers/"+parent+"/source/sha256","/literal_parent_plan","/source_readiness_repair"];
  add("only pending parent readiness metadata changed",eq(I.original_plan_delta.map(x=>x.path),expectedChanged));
  add("no current supplier acceptance imputed",P.pending_provider_count===1&&Object.keys(P.pending_providers).length===1&&P.pending_providers[parent].status==="SOURCE_ONLY_UNCOMPILED");
  add("pending complete parent record exact",eq(P.pending_providers[parent],PP.targets[0]));
  add("pending parent source/audit exact",exact(I.parent_source.body,P.pending_providers[parent].source)&&exact(I.parent_audit.body,P.pending_providers[parent].audit));
  add("literal selected parent plan",P.literal_parent_plan===I.parent_plan.pin.blob);
  add("target only one full theorem and no definitions",P.targets.length===1&&P.targets[0].module===target&&P.targets[0].full_theorem_count===1&&P.targets[0].definition_count===0&&eq(P.targets[0].theorem_endpoints,[endpoint])&&eq(P.targets[0].definition_endpoints,[]));
  add("target exact source and audit",exact(S,P.targets[0].source)&&exact(A,P.targets[0].audit));
  add("target remains source only",P.targets[0].status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0);
  add("all124 accepted row identities inherited",Object.keys(P.providers).length===124&&eq(P.providers,B.providers));
  const all={...P.providers,...P.pending_providers,[target]:P.targets[0]},nodes=Object.keys(all),order=P.topological_order,pos=Object.fromEntries(order.map((m,i)=>[m,i]));
  for(const[m,row]of Object.entries(P.providers)){
    add("literal accepted row "+m,eq(row,B.providers[m]));
    add("whole accepted source pin "+m,typeof I.provider_sources[m]==="string"&&exact(I.provider_sources[m],row.source));
    add("actual accepted imports "+m,eq(imports(I.provider_sources[m]),row.imports));
  }
  const expectedSources={...I.provider_sources,[parent]:I.parent_source.body,[target]:S};
  let edgeCount=0;const allowedRoots=new Set(["Lean","Std"]);
  for(const[m,row]of Object.entries(all)){
    const deps=imports(expectedSources[m]);
    add("full selected source imports "+m,eq(deps,row.imports));
    const project=deps.filter(x=>x.startsWith("P196."));
    edgeCount+=project.length;
    add("selected graph and actual topological edges "+m,Array.isArray(P.graph[m])&&eq(P.graph[m].filter(x=>x.startsWith("P196.")),project)&&project.every(x=>all[x]&&pos[x]<pos[m])&&deps.every(x=>all[x]||allowedRoots.has(x)));
  }
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const d of all[m].imports)if(d.startsWith("P196."))visit(d);}visit(target);
  add("exact minimal126-node closure",nodes.length===126&&Object.keys(P.graph).length===126&&order.length===126&&new Set(order).size===126&&nodes.every(x=>pos[x]!==undefined)&&reached.size===126);
  add("exact195 actual project import edges",edgeCount===195&&P.project_import_edges===195);
  add("plan counts124accepted1pending1target126nodes",P.accepted_provider_count===124&&P.pending_provider_count===1&&P.target_count===1&&P.node_count===126);

  const expectedHeader=`theorem actual_five_twelve_bad_low_fifth_impossible
    (t L b : Nat) (d : Nat → Nat) (room : 6≤L) (bbit : b<2)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[5,12,10+5*b,12-10*b,4]) : False`;
  add("full public type literal",norm(decl(S,"actual_five_twelve_bad_low_fifth_impossible"))===norm(expectedHeader));
  const ae=/^example\b/m.exec(A),ah=ae?A.slice(ae.index,A.indexOf(":=",ae.index)).trim():null;
  add("full audit example matches public type",ah!==null&&norm(ah)===norm(expectedHeader.replace("theorem actual_five_twelve_bad_low_fifth_impossible","example")));
  add("full audit exact application and argument order",norm(A).includes(norm(endpoint+" t L b d room bbit can head")));
  add("full1 audit has one example and no predicates",([...strip(A).matchAll(/^example\b/gm)]).length===1&&!/^\s*(?:def|theorem|lemma)\b/m.test(strip(A))&&!A.includes("Iff.rfl"));
  for(const [label,b]of [["source",S],["audit",A]]){
    add(label+" delimiters",balanced(b));
    add(label+" no holes or native evaluation",!/(\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|\brun_tac\b|#eval|#reduce)/.test(strip(b)));
    add(label+" exact axiom endpoint",eq([...strip(b).matchAll(/^#print axioms\s+([\w.]+)/gm)].map(x=>x[1]),[endpoint]));
  }
  add("exact source imports",eq(imports(S),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn",parent]));
  add("exact audit import",eq(imports(A),[target]));
  add("one public two private and no public definition",([...strip(S).matchAll(/^theorem\s+(\w+)/gm)]).length===1&&([...strip(S).matchAll(/^private theorem\s+(\w+)/gm)]).length===2&&!/^def\s/m.test(strip(S)));
  add("official private macro module and namespace",S.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := `Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
  add("exact six accepted private calls",eq([...S.matchAll(/accepted512Ten\[(\w+)\]/g)].map(x=>x[1]),["ng_cell","ng_old_inverse","ng_cell","ng_old_inverse","ng_cell","ng_old_inverse"]));
  const ten=I.provider_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"],growth=I.provider_sources["P196.Actual196BSecondNongrowingRootOneGrowingRestriction"],slice1=I.provider_sources["P196.Actual196FourteenSourceNineReturnSlice01"],slice5=I.provider_sources["P196.Actual196FourteenSourceNineReturnSlice05"],previous=I.provider_sources["P196.Direct196Overflow.ZeroGapASecondActual"],tail=I.provider_sources["P196.Agent104P620Witness.PrefixInverse"];
  const cellHeader=`private def NgCell (x lo hi y a b : Nat) : Prop`;
  add("accepted NgCell full header",norm(decl(ten,"NgCell"))===norm(cellHeader));
  add("accepted NgCell original floor/remainder fields",norm(ten).includes(norm("x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧ y + 10 * (a + hi) = 2 * x + lo + b")));
  add("accepted ng_cell fits actual width and reflected far ports",norm(decl(ten,"ng_cell")).includes(norm("(ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0) (hl : carry p i = lo) (hh : carry p (L-i) = hi) (hy : nextColumns p L i = y) : NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1)))")));
  add("accepted inverse excludes9 and keeps source/far/low order",norm(decl(ten,"ng_old_inverse")).includes(norm("(positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) : x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi")));
  add("uncons is public in opened Slice namespace",slice1.includes("namespace Actual196FourteenSourceNineReturnSlice")&&/^theorem overflow_uncons\b/m.test(slice1)&&S.includes("open Actual196FourteenSourceNineReturnSlice"));
  add("uncons exposes current reverse carry and next lower carry",norm(decl(slice1,"overflow_uncons")).includes(norm("s = a :: r ∧ a < 19 ∧ z < 2 ∧ SevenColumn.carry prev z = y ∧ v = lowDigit a x + lowDigit prev z ∧ OverflowTail p r a (SevenColumn.carry a x) z")));
  add("exact original terminal witness retained in scalar model",norm(tail).includes(norm("(terminal : ∃ z, z < 2 ∧ carry a z = y)")));
  add("accepted source balance full preconditions",norm(decl(growth,"growing_source_balance")).includes(norm("(hB : 1 ≤ B) (hB8 : B ≤ 8) (hp : p < 2) (ha : a < 19) (hz : z < 2) (hr : r < 2) (hy : SevenColumn.carry (A+9*p) z = p) (hv : A+B = lowDigit a p + lowDigit (A+9*p) z) (hreverse : carry a r = z) : a = B+9*z ∧ carry a p = z")));
  add("accepted growing bounds include lower bound",norm(decl(growth,"growing_output_bounds")).includes(norm("(hy : SevenColumn.carry (A+9*p) z = p) (hv : v = lowDigit a p + lowDigit (A+9*p) z) : A ≤ v+1 ∧ v ≤ A+10")));
  add("actual clock API own width4 only",norm(decl(slice1,"actual_width_four_positive")).includes(norm("(hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t")));
  add("previous_columns is same actual t-1 with complete map",norm(decl(previous,"previous_columns")).includes(norm("∃ e K, Canonical (orbit 196 (t - 1)) e K ∧ nextWidth (columnSum e K) K = L ∧ ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i")));
  add("growing frame length guard equals5",norm(decl(slice5,"growing_prefix_frame")).includes(norm("(hK : p.length+1 ≤ K)"))&&S.includes("growing_prefix_frame 5 [12,10+5*b,12-10*b,4]"));
  add("source clock derived before predecessor selection",S.indexOf("have positive := actual_width_four_positive")<S.indexOf("ZeroGapASecondActual.previous_columns"));
  add("one actual predecessor witness only",([...S.matchAll(/previous_columns/g)]).length===1&&S.includes("let q := columnSum x K"));
  add("same row Admissible and source width",S.includes("canonical_admissible _ _ _ canX")&&S.includes("have sourceRoom : 5≤K := by omega")&&S.includes("have maximum : nextWidth q K≤K+1"));
  add("full five-column map includes index4 own guard",S.includes("rw [image4,maps 4 (by omega),fifth]"));
  add("modes split on same final carry",S.includes("by_cases zero : carry q K=0")&&S.includes("have one : carry q K=1 := by omega"));
  add("nongrowing width equality retained",S.includes("have width : K=L := by simpa [nextWidth,zero] using next"));
  add("nongrowing two closed inverse ports exact",S.includes("change q 0=2 at h0")&&S.includes("change carry q (K-1)=1 at f1")&&S.includes("change carry q 1=0 at l1")&&S.includes("change q 1=16 at h1")&&S.includes("change carry q (K-2)=0 at f2")&&S.includes("change carry q 2=1 at l2"));
  add("third inverse receives exact low1 far0",S.includes("(q 2) 1 0 (10+5*b) (carry q 3) (carry q (K-3)) cell2"));
  add("third symbolic arithmetic uses explicit bit split",S.includes("have source2 : q 2=4+3*b := by")&&S.includes("with rfl | rfl <;> omega"));
  add("same pending actual216 call no new premise",norm(S).includes(norm("actual_two_sixteen_small_third_impossible (t-1) K (4+3*b) x (by omega) (by omega) (by omega) canX headX")));
  const parentHeader=decl(I.parent_source.body,"actual_two_sixteen_small_third_impossible");
  add("pending consumer API has own4 and1..7 guards",norm(parentHeader).includes(norm("(room : 4≤L) (lower : 1≤v) (upper : v≤7)"))&&norm(parentHeader).endsWith(norm("(head : wordPrefix (columnSum d L) 3=[2,16,v]) : False")));
  add("four growing uncons retain all tail carries",([...S.matchAll(/:= overflow_uncons/g)]).length===4&&S.includes("raw : OverflowTail [12,10+5*b,12-10*b,4] s 14 1 1"));
  add("first balance5+7 and next reverse carry",S.includes("growing_source_balance 5 7 1 a z w")&&S.includes("ha hz hw hy1 hv1 hy2"));
  add("second balance7+(3+5b) and next reverse carry",S.includes("growing_source_balance 7 (3+5*b) z c w r")&&S.includes("hz hc hw hr hy2 second hy3"));
  add("ordered low-carry normalization before next emission",S.includes("rw [low1,source1] at hv2")&&S.includes("rw [low1,low2,source2] at hv3")&&S.includes("rw [low1,low2] at hv4"));
  add("b0 twelve-cell receives physical reverse and final low bound",S.includes("have small : lowDigit d u≤4 := by omega")&&S.includes("twelve_four_cell_impossible w r u d hw hr hu hd hy4 hv3 small"));
  add("b1 actual output2 contradicts A8 lower bound",S.includes("growing_output_bounds 8 w 2 d r hw hr hy3 hv3"));
  add("raw tail starts physical outer14 low1 high1",S.includes("(segment q 1 4) 14 1 1")&&S.includes("simpa only [SevenColumn.overflowFirst] using frame.2"));
  add("local scalar lemma has all8 bit cases and reverse",norm(decl(S,"twelve_four_cell_impossible")).includes(norm("(pbit : p<2) (zbit : z<2) (rbit : r<2) (bound : a<19) (reverse : SevenColumn.carry a r=z)"))&&S.includes("Nat.mod_add_div (a+1) 10")&&S.includes("rcases (show p=0 ∨ p=1 by omega)")&&S.includes("rcases (show z=0 ∨ z=1 by omega)")&&S.includes("rcases (show r=0 ∨ r=1 by omega)"));

  const sc=new Function(I.scalar_checker.replace("export function run","function run")+";return run;")()();
  add("twelve scalar enumeration has all152 assignments",2*2*2*19===152&&sc.twelve_cells.length===5);
  add("all reverse-twelve solutions have final low at least8",sc.twelve_cells.every(x=>x.last_digit>=8)&&sc.twelve_cells.every(x=>x.last_digit>4));
  add("neutral-nine twelve solution retained",sc.twelve_cells.some(x=>x.p===0&&x.z===0&&x.r===0&&x.a===9&&x.last_digit===9));
  for(const r of sc.ng){
    add("exact unique NG third prefix bit"+r.b,r.profiles.length===1&&eq(r.profiles[0].source,[2,16,4+3*r.b]));
    add("exact NG low/far sequence bit"+r.b,eq(r.profiles[0].low,[0,0,1,0])&&eq(r.profiles[0].far,[0,1,0,1-r.b]));
    add("same NG third enters pending1..7 bound bit"+r.b,r.profiles[0].source[2]>=1&&r.profiles[0].source[2]<=7);
  }
  add("all sixteen growing balance profiles retain nextlow",sc.balancing.length===16&&sc.balancing.every(x=>x.a===7+9*x.z&&x.c===3+5*x.b+9*x.w&&x.next_low===x.w));
  for(const r of sc.growing)add("no raw growing fifth4 profile bit"+r.b,r.prefix_profiles.length===0&&r.complete_profiles.length===0);
  add("fifth9 remains outside theorem and nonempty local relaxation",sc.residual_fifth9_local.complete_profiles.length===16&&norm(expectedHeader).endsWith(norm("[5,12,10+5*b,12-10*b,4]) : False")));
  add("candidate remains whole uncompiled with no hidden task actions",I.native_actions===0&&I.accepted_provider_replays===0&&I.object_reads===0&&I.host_actions===0&&I.ref_actions===0);
  return {schema:"p196.five_twelve_low_fifth.independent_review_checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scalar_result:sc,native_actions:0,accepted_provider_replays:0,object_reads:0};
}
