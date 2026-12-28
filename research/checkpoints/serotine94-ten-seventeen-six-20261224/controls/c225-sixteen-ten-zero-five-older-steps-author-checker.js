function checkSixteenTenZeroPacket(p,h) {
  const checks=[], add=(name,pass)=>checks.push({name,pass:!!pass});
  const id=(t,r)=>h.git(t)===r.blob&&h.bytes(t)===r.bytes&&h.sha256(t)===r.sha256;
  const s=p.complete_source,a=p.complete_audit,ns="Direct196Nongrowth.SixteenTenZeroFiveOlderSteps";
  const n="physical_five_older_steps_sixteen_ten_zero",at=s.indexOf("theorem "+n+"\n");
  const sh=s.slice(at,s.indexOf(" := by",at)),aa=a.indexOf("example\n");
  const ah=a.slice(aa,a.indexOf(" := by",aa));
  const names=t=>[...t.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  const args=["c","e","f","g","h","i","LC","LE","LF","LG","LH","LI","haE","haF","haG","haH","haI","ec","fe","gf","hg","ih","prefixData"];
  add("complete source identity",id(s,p.source));
  add("complete audit identity",id(a,p.audit));
  add("one public theorem", (s.match(/^theorem /gm)||[]).length===1);
  add("twenty private theorems",(s.match(/^private theorem /gm)||[]).length===20);
  add("four data definitions",(s.match(/^def /gm)||[]).length===4);
  add("full23 ordered inputs",names(sh).length===23&&JSON.stringify(names(sh))===JSON.stringify(args));
  add("literal complete audit type",ah.slice(7)===sh.slice(("theorem "+n).length));
  add("ordered audit application",a.includes("exact "+ns+"."+n+"\n    "+args.join(" ")));
  add("one qualified axiom query",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+ns+"."+n));
  add("exact namespace",s.includes("namespace "+ns+"\n")&&s.endsWith("end "+ns+"\n"));
  add("ordinary options only",(s.match(/^set_option .*$/gm)||[]).join("\n")==="set_option autoImplicit false\nset_option Elab.async false");
  add("no proof placeholder or added axiom",!/\bsorry\b|\badmit\b|^axiom\s/m.test(s));
  add("no resource increase",!/maxHeartbeats|maxRecDepth|set_option.*timeout/.test(s+a));
  add("no native or lookup evaluation",!/native_decide|#eval|lookup/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
  add("no canonical choice",!/canonical_exists|orbit_positive|previous_columns/.test(s));
  add("complete data result",sh.endsWith("SixteenTenZeroFiveOlderData c e f g h i LC LE LF LG LH LI"));
  add("five exact correlated profiles",[
    "NongrowingThreeData e LE LC 8 5 0 0 0 0 0 0 0",
    "NongrowingThreeData f LF LE 4 2 10 0 0 1 0 1 0",
    "NongrowingThreeData g LG LF 2 1 5 0 0 0 0 0 0",
    "NongrowingThreeData h LH LG 1 0 12 0 0 1 0 1 1",
    "GrowingTenNineTwoData i LI LH"].every(t=>s.includes(t)));
  const calls=["physical_sixteen_ten_zero e c LE LC haE ec prefixData",
    "physical_eight_five_zero f e LF LE haF fe eData.2.2.2.1",
    "physical_four_two_ten g f LG LF haG gf fData.2.2.2.1",
    "physical_two_one_five h g LH LG haH hg gData.2.2.2.1",
    "physical_one_zero_twelve i h LI LH haI ih hData.2.2.2.1"];
  add("same five ordered physical calls",calls.every(t=>s.includes(t))&&calls.map(t=>s.indexOf(t)).every((v,j,z)=>j===0||v>z[j-1]));
  add("whole original hypothesis constructor",s.includes("exact ⟨haE, haF, haG, haH, haI, ec, fe, gf, hg, ih, prefixData,\n    eData, fData, gData, hData, iData⟩"));
  add("all five source fits derived",(s.match(/have fit := input_width_ge_four /g)||[]).length===5);
  add("oldest reflected carry remains bounded",s.includes("carry p (L - 3) ≤ 1\n\n")&&s.includes("highOneZero, highTwoZero, highThreeBound⟩"));
  const ctx=p.complete_source_context,g=p.literal_import_graph,c=p.complete_construction_conservation;
  add("four source nodes and four edges",ctx.length===4&&g.node_count===4&&g.edge_count===4&&g.edges.length===4);
  add("all complete context source identities",ctx.every(r=>id(r.complete_text,r.pin)));
  const edges=ctx.flatMap(r=>r.direct_imports.filter(m=>m!=="Std").map(m=>({from:r.module,to:m})));
  add("literal import graph",JSON.stringify(edges)===JSON.stringify(g.edges));
  add("three original records preserved",c.minimal_context_original_records.every((r,j)=>h.canonical(r)===h.canonical(ctx[j])));
  add("nine exact called public headers",p.complete_called_public_interfaces.length===9&&p.complete_called_public_interfaces.every(r=>ctx.some(x=>x.module===r.module&&x.pin.blob===r.source.blob&&x.complete_text.includes(r.complete_header))));
  const r=c.exact_private_reuse;
  add("five complete private literal donors",r.count===5&&r.rows.length===5&&r.rows.every(x=>r.donors.some(d=>d.pin.blob===x.donor_source.blob&&d.complete_source.includes(x.complete_text))&&s.includes(x.complete_text)));
  let f=r.complete_new_source_skeleton;
  for(const x of r.rows)f=f.replace(x.marker,x.complete_text);
  add("literal source forward",f===s);
  let inv=s;
  for(const x of [...r.rows].reverse())inv=inv.replace(x.complete_text,x.marker);
  add("literal source inverse",inv===r.complete_new_source_skeleton);
  add("five construction parts",c.source_parts.length===5&&c.source_parts.map(x=>x.complete_text).join("")===s&&c.source_parts.every(x=>h.bytes(x.complete_text)===x.bytes&&h.sha256(x.complete_text)===x.sha256));
  add("complete conservation source and audit",c.complete_source===s&&c.complete_audit===a);
  const z=c.literal_one_zero_proof_prefix;
  add("literal one-zero initial proof",z.literal_in_new&&s.includes(z.complete_text)&&z.donor_complete_source.includes(z.complete_text));
  add("scope 1 module 1 endpoint full23",p.scope.fresh_modules===1&&p.scope.public_endpoints===1&&p.scope.explicit_inputs===23&&p.public_interfaces[0].explicit_inputs===23);
  add("bounded saved lookup boundary",p.prior_work_boundary.default_queries.length===7&&p.prior_work_boundary.no_requery===true);
  add("fourteen separate source assessments",p.source_assessments.length===14);
  add("independent and native still pending",p.independent_review.status==="PENDING"&&p.native.execution==="NOT_RUN"&&p.native.performance==="UNMEASURED");
  return {check_count:checks.length,all_pass:checks.every(x=>x.pass),checks};
}