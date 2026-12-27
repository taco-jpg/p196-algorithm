"use strict";
function verify(input) {
  const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
  const checks=[];
  const check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
  const data=input.build_input, out=input.outputs;
  check("schema",data.schema==="p196-centered-first-hit-same-rows-author-input-v1",data.schema);
  for(const [name,b] of Object.entries(data.bodies)){
    const p=pin(b.raw);
    check("body."+name+".bytes",p.bytes===b.pin.bytes,{expected:b.pin.bytes,actual:p.bytes});
    check("body."+name+".sha256",p.sha256===b.pin.sha256,p.sha256);
    check("body."+name+".git",p.git_blob===b.pin.git_blob,p.git_blob);
  }
  for(const [name,o] of Object.entries(out)){
    const p=pin(o.raw);
    check("output."+name+".bytes",p.bytes===o.pin.bytes,p.bytes);
    check("output."+name+".sha256",p.sha256===o.pin.sha256,p.sha256);
    check("output."+name+".git",p.git_blob===o.pin.git_blob,p.git_blob);
  }
  const built=new Function("input",input.builder)(JSON.parse(JSON.stringify(data)));
  for(const [name,o] of Object.entries(out)) check("build."+name,built[name]===o.raw,{complete_bytes:o.pin.bytes});
  const source=out.source.raw,audit=out.audit.raw;
  const declarations=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  const expected=data.endpoints.map(e=>e.name);
  check("public.endpoint.list",JSON.stringify(declarations)===JSON.stringify(expected),declarations);
  function arity(header){
    const first=header.indexOf("\n");
    const tail=header.slice(first);
    let i=0,count=0;
    while(i<tail.length){
      while(/\s/.test(tail[i]||"")&&i<tail.length)i++;
      if(tail[i]!=="(")break;
      let depth=1,j=i+1;
      while(j<tail.length&&depth){if(tail[j]==="(")depth++;if(tail[j]===")")depth--;j++;}
      if(depth)throw Error("unclosed binder");
      const inside=tail.slice(i+1,j-1),colon=inside.indexOf(":");
      if(colon<0)throw Error("untyped binder");
      count+=inside.slice(0,colon).trim().split(/\s+/).length;
      i=j;
    }
    return count;
  }
  function decl(raw,name){
    const at=raw.indexOf("theorem "+name+"\n");
    if(at<0)throw Error("missing declaration "+name);
    const rest=raw.slice(at),next=rest.slice(1).search(/\n(?:theorem |#print axioms |end )/);
    const whole=next<0?rest:rest.slice(0,next+1);
    const split=whole.indexOf(" := by\n");
    if(split<0)throw Error("missing proof separator");
    return {header:whole.slice(0,split),whole};
  }
  for(const e of data.endpoints){
    const d=decl(source,e.name);
    check("endpoint."+e.name+".arity",arity(d.header)===e.arity,e.arity);
    check("endpoint."+e.name+".header",d.header===e.header,{complete_header:e.header});
    check("endpoint."+e.name+".proof",d.whole.trimEnd()===(e.header+e.proof).trimEnd(),"exact complete proof body");
    check("audit."+e.name+".literal",audit.includes(e.header.replace("theorem "+e.name,"example")+" := by\n"),"same complete domain and conclusion");
    check("audit."+e.name+".axioms",audit.includes("#print axioms "+data.module+"."+e.name),"whole endpoint");
  }
  check("audit.example.count",(audit.match(/^example$/gm)||[]).length===3,3);
  check("source.options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)&&audit.includes(x)),"same strict candidate source/audit options");
  check("imports.exact",JSON.stringify(source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))===JSON.stringify(data.required_claims.imports),data.required_claims.imports);
  check("no.holes",!/\b(sorry|admit|native_decide|unsafe)\b/.test(source+audit),"static token scan");
  check("no.custom.axiom",!/^axiom\s/m.test(source+audit),"static declaration scan");
  check("no.function.extensionality",!/\b(funext|propext)\b/.test(source),"only finite column/carry agreement is used");
  check("no.false.endpoint",!data.endpoints.some(e=>/\bFalse\b|¬/.test(e.header)),"no centered exclusion is claimed by this source");
  check("no.pending.leaf.import",!source.includes("CenteredNines")&&!source.includes("physical_centered"),"pending uniform leaf is not imported or called");
  const F=data.bodies.Foundation.raw;
  const P=data.bodies.PrefixObstruction.raw;
  const FP=data.bodies.FullProfiledFrontier.raw;
  const GP=data.bodies.GlobalFrontier.raw;
  const PP=data.bodies.ProfiledFrontier.raw;
  const D=data.bodies.Double.raw;
  check("api.width",F.includes("theorem numeric196_width_bounds (K : Nat)")&&F.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"),"exact accepted width lower/upper statement");
  check("api.canonical.agreement",P.includes("theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)")&&P.includes("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i"),"exact width plus finite columns");
  check("api.iterate",F.includes("theorem iterPairs_representation (n : Nat) (d q : Nat → Nat) (L k : Nat)")&&F.includes("∃ e, Canonical (orbit n k) e (iterPairs q L k).1"),"literal finite iterate representation");
  check("api.orbit.add",F.includes("theorem orbit_add (n a b : Nat)")&&F.includes("orbit n (a + b) = orbit (orbit n a) b"),"LychrelCertificates namespace; reverse rewrite used");
  check("api.carry.agreement",F.includes("theorem carry_congr_upto (q r : Nat → Nat) (L : Nat)")&&F.includes("∀ i, i ≤ L → carry q i = carry r i"),"same finite columns transfer carry through endpoint");
  check("api.run.start",GP.includes("start : Canonical (orbit 196 (t - k + 1)) e L"),"same supplied e and L");
  check("api.profiled.run",PP.includes("run : NongrowthRun t L k d e"),"retained same d/e witnesses");
  check("api.full.run",FP.includes("profiled : ProfiledRun t L k d e")&&FP.includes("terminal_guard : TerminalGuard k L e"),"same full profile");
  check("api.guard3",FP.includes("| 3 => ∀ i, i < L → DoubleLowGuard (columnSum e L i)")&&FP.includes("(L - 1 - i)"),"exact reflected inlet indexing");
  check("guard.definition",D.includes("def DoubleLowGuard (a s t : Nat) : Prop")&&D.includes("(a % 5 = 2 ∧ s = 0 ∧ t ≤ 1)"),"external Double namespace, not Foundation");
  const s1=data.endpoints[0],s2=data.endpoints[1],s3=data.endpoints[2];
  check("width.same.F",s1.proof.includes("numeric196_width_bounds (t-3)")&&s1.proof.includes("(orbit 196 (t-3)) f z (2*cut+1) W hf hz"),"width bound applies to exact older actual F");
  check("width.integer.threshold",8*13<108&&108<=8*14,{late_t_min:104,derived_eight_cut_min:108,minimum_cut:14});
  check("width.no.prefix.premise",!s1.header.includes("columnSum")&&!s1.header.includes("Admissible"),"only canonical actual row and global late threshold");
  check("time.seven.offset",s2.proof.includes("have hTime : t-3+7=t+4 := by omega"),"3<=t handles natural subtraction");
  check("time.start.offset",s3.proof.includes("have hStartTime : t+6-3+1=t+4 := by omega"),"global terminal time=t+6 and block length3");
  check("iterate.same.f",s2.proof.includes("(orbit 196 (t-3)) f (columnSum f (2*cut+1)) (2*cut+1) 7"),"literal seven additions from same canonical f");
  check("iterate.same.s",s2.proof.includes("(orbit 196 (t+4)) y s z.1 L hyAt hs"),"canonical uniqueness joins SAME actual s");
  check("columns.orientation",s2.proof.includes("(hCols i (by omega)).symm.trans (hRep i (by omega))"),"actual s column equals literal iterate column");
  check("carries.complete",s2.proof.includes("carry_congr_upto (columnSum s L) z.2 L hFinite"),"all positions0..L, no extra carry hypothesis");
  check("full.run.no.replacement",s3.proof.includes("hRun.profiled.run.start")&&s3.proof.includes("hRun.terminal_guard (cut+2) hIndex"),"same full run for both canonical start and guard");
  check("center.width.orientation",s3.proof.includes("hSame.1.symm.trans hWidth"),"L equals exact seventh-iterate width");
  check("center.reflection",s3.proof.includes("have hReflection : L-1-(cut+2)=cut+2 := by omega"),"odd center at cut+2");
  check("center.guard.transfer",s3.proof.includes("rw [hReflection] at hGuard")&&s3.proof.includes("hSame.2.1 (cut+2) hIndex")&&s3.proof.includes("hSame.2.2 (cut+2)"),"coefficient and both incoming carries are transferred");
  check("next.carry.actual",s3.header.includes("carry (nextColumns (columnSum s L) L) (cut+2)"),"next-row carry sum remains literal actual source; no smallness premise");
  check("both.F5.unrestricted",data.endpoints.every(e=>!/\bF5\b|f 5|columnSum f .* 5/.test(e.header)),"no arm silently discarded");
  check("existing.actual.scope",data.bodies.RichActual24R3.raw.includes("intro hGroup hF6")&&data.bodies.RichActual24R3.raw.includes("intro hGroup hF6\n"),"source supplies the rich frame only under F5=6 guard");
  check("existing.center.scope",data.bodies.Center37.raw.includes("(N=2*cut →")&&data.bodies.Center37.raw.includes("b cut=18 ∧ f cut=16"),"conditional exact center, not blanket first-exit equality");
  check("source.pending.status",source.includes("SOURCE_ONLY_UNCOMPILED"),"no native acceptance claim");
  const findings=[
    "This is an author DATA/source audit, not a Lean execution or independent proof verification.",
    "The first endpoint derives cut>=14 from the actual older F width; it therefore supplies a pending leaf premise cut>=13 without adding an actual caller assumption.",
    "Seven actual additions from time t-3 reach time t+4; the global last-block time t+6 and block length3 select exactly that same S row.",
    "The canonical join compares widths and all finite column sums, not irrelevant infinite function tails.",
    "Carry equality follows from the existing public finite-column congruence theorem, including the width endpoint.",
    "For width2*cut+5, cut+2 is its own reflected index; the guard pullback preserves both identical incoming carries.",
    "The third guard argument remains the exact nextColumns carry sum of the supplied actual S, so no unproved bound on a later row is introduced.",
    "The glue does not assume either F5 branch and can consume either correlated uniform-leaf center case.",
    "The already-held actual rich center producer supplies only its existing F5=6 branch. The F5=15 centered shape remains conditional until an exact producer is bound.",
    "The uniform centered-family leaf remains an external pending obligation; this module contains no False endpoint or whole-family exclusion.",
    "No native execution, host operation, provider original acquisition, branch mutation, or old scalar census was performed.",
    "All new source/audit outputs were generated from a saved builder and complete inputs; the report preserves exact output and dependency identities."
  ];
  return {schema:"p196-centered-first-hit-same-rows-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,findings_count:findings.length,checks,findings,outputs:Object.fromEntries(Object.entries(out).map(([n,o])=>[n,o.pin])),dependencies:Object.fromEntries(Object.entries(data.bodies).map(([n,o])=>[n,o.pin])),execution:{kind:"cloud JavaScript DATA only",native:0,old_census:0,host:0,provider_original:0,ref_mutations:0}};
}
return verify(input);
