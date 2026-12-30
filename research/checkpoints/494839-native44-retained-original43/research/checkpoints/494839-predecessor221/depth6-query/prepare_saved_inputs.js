function prepareRemaining7Depth6Inputs(payload,H) {
  "use strict";
  const checks=[];
  const ck=(pass,label,detail=null)=>{checks.push({label,pass:pass===true,detail});if(pass!==true)throw Error(label);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const expected={
    predecessor_result:{git_blob:"a566831e744d573773e94e4c9522b799603c5294",bytes:2894366,sha256:"2d0d8b96bd203898881037943900f3a40837d21d5851e395a1f54eec2b0e69a2"},
    predecessor_input:{git_blob:"f090fabd808aa29397242c6299141840469b6357",bytes:564523,sha256:"6b87851b40bb48a1dddc3ab33ca9b2fd3962330e01a1b29f86fdde7e3c94df18"},
    seven_source:{git_blob:"93a2c7bead9ab1750cedfd781c070fc16ca97a7c",bytes:12416,sha256:"520eca3036eb859b01cfe093c697f07aac7f56877c19bed464c0ed8ce8114a76"},
    canonical_entry:{git_blob:"2229262c365c2b7058ca1c7b61561565f46a6c2d",bytes:2080,sha256:"7623cddb6047d1cd4f4476b82c603b9055e1842cf8abb2dad0fd1b22a1a2ab61"},
    cache_audit:{git_blob:"ef5d9968cf9fa9cdbe8a1765e63e0206e6ded135",bytes:4634,sha256:"fa512166d748fa66f045d7d543315450289cbaf6ec799d9ba4e936b46013ae2f"}
  };
  for(const [name,pin] of Object.entries(expected))ck(eq(H.pin(payload[name]),pin),"EXACT_INPUT_PIN",{name,pin});
  const prior=JSON.parse(payload.predecessor_result),oldInput=JSON.parse(payload.predecessor_input);
  const audit=JSON.parse(payload.cache_audit),source=payload.seven_source;
  ck(prior.status==="COMPLETE"&&prior.scope.source_phase===53&&prior.scope.terminal_phase===69&&
    prior.scope.roots===97&&prior.context_table.length===1029&&prior.root_context_groups.length===97&&
    prior.counts.surviving_roots===7&&prior.counts.terminal_parent_incidence_witnesses===72,"EXACT_ORIGINAL97_SCOPE");
  ck(audit.counts.compatible_complete_physical_records===0&&audit.operations.query===0&&
    audit.operations.physical_predicate===0,"AUDITED_EMPTY_COMPATIBLE_CACHE");
  ck(payload.canonical_entry.includes("extensions6 Terminal22Selected16Remaining97LateConcrete.surviving53"),
    "EXACT_CANONICAL_SOURCE6");
  const defBody=name=>{
    const m=new RegExp("^(?:private )?def "+name+" : List (?:Nat|\\(List Nat\\)) := ([^\\n]+)$","m").exec(source);
    ck(!!m,"EXACT_LITERAL_DEFINITION",{name});return m[1];
  };
  ck(defBody("surviving53")==="((liveSourcePart0000 ++ liveSourcePart0001) ++ (liveSourcePart0002 ++ liveSourcePart0003))",
    "EXACT_SURVIVING_APPEND_ORDER");
  const rowNames=[];
  for(let i=0;i<4;i++){
    const name="liveSourcePart"+String(i).padStart(4,"0"),body=defBody(name);
    ck(/^\[sourceRow\d{4}(,sourceRow\d{4})*\]$/.test(body),"EXACT_LIVE_PART_ROW_IDENTIFIERS",{name});
    rowNames.push(...body.slice(1,-1).split(","));
  }
  const seven=rowNames.map(name=>JSON.parse(defBody(name)));
  const rootIds=[74,75,79,80,93,94,95];
  ck(eq(rowNames,rootIds.map(i=>"sourceRow"+String(i).padStart(4,"0")))&&seven.length===7,"EXACT_SEVEN_SOURCE_ORDER");
  ck(eq(prior.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH69").map(r=>r.root),rootIds),"RETAINED_SEVEN_CLASSIFICATION");
  ck(eq(prior.root_context_groups,oldInput.roots)&&eq(prior.context_table,oldInput.context_table),
    "ORIGINAL_RESULT_INPUT_CONTEXTS_UNCHANGED");
  const predecessor_roots=[],roots=[],context_table=[];
  let originalIncidences=0;
  rootIds.forEach((rid,group)=>{
    const pr=prior.root_context_groups[rid],summary=prior.root_summaries[rid];
    ck(pr.id===rid&&summary.root===rid&&eq(pr.prefix,seven[group])&&
      eq(pr.context_ids,summary.parent_incidence_ids)&&pr.source_terminal53_node_id===summary.source_terminal53_node_id,
      "EXACT_SAVED_PREDECESSOR_ROOT",{rid});
    predecessor_roots.push(pr);originalIncidences+=pr.context_ids.length;
    for(let x=0;x<19;x++){
      const root={id:roots.length,predecessor_root_id:rid,source_terminal53_node_id:pr.source_terminal53_node_id,
        fifth_prefix:pr.prefix.slice(),sixth_coefficient:x,prefix:pr.prefix.concat([x]),
        context_ids:[],source_context_ids:pr.context_ids.slice()};
      for(const source_context_id of pr.context_ids){
        const old=prior.context_table[source_context_id];
        ck(old.id===source_context_id&&old.root===rid&&old.source_terminal53_node_id===pr.source_terminal53_node_id,
          "EXACT_PREDECESSOR_PARENT_CONTEXT",{rid,x,source_context_id});
        const c={id:context_table.length,root:root.id,predecessor_root_id:rid,
          source_terminal53_node_id:pr.source_terminal53_node_id,sixth_coefficient:x,
          source_context_id,source_binding:old};
        root.context_ids.push(c.id);context_table.push(c);
      }
      roots.push(root);
    }
  });
  ck(originalIncidences===72&&roots.length===133&&context_table.length===1368,"EXACT_7_BY19_AND72_BY19");
  ck(new Set(roots.map(r=>r.prefix.join(","))).size===133,"DISTINCT_SIX_PREFIXES");
  ck(roots.every(r=>r.prefix.length===6&&r.prefix.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18)),
    "SIX_PREFIX_LITERAL_DOMAIN");
  ck(eq(roots.map(r=>r.prefix),seven.flatMap(q=>Array.from({length:19},(_,x)=>q.concat([x])))),
    "EXACT_EXTENSIONS6_LITERAL_COVERAGE");
  const provenance={
    source_result:expected.predecessor_result.git_blob,source_transport:"cf233b04d06e75be6d1c85d4e034e528c26a15a6",
    source_execution:"61ffc16b17aefc12051e6acbdb6f820b3950bfbd",source_input:expected.predecessor_input.git_blob,
    source_seven:expected.seven_source.git_blob,canonical_entry:expected.canonical_entry.git_blob,
    finite97_peer:"b8cc8b496b0f4f67a75546058624987460f54a6f",
    depth6_support:"4d06117f456a41221d915c4bf5186c3519e4f28d",
    depth6_defs:"cf22cacde72c8ccbaa4a9e5894f9739dfc97961f",
    depth6_consumer:"b467a097d4e9c33eacedd224f28217baee84a664",
    depth6_source_peer:"03ec64de8ecf896b3aa964787df6d1aeb1ee2874",
    actual_carry_guards:"54a0d2fcde031876937696a7524349d4eb8a1d3b",
    carry_guard_peer:"d547db13a43fd4fec1c5f4361f8b3d188cab391d",
    late_transport:"38c226ac2c25589206660c9cc8fd6ff851f64afc",
    cache_audit:expected.cache_audit.git_blob,cache_audit_handoff:"160da955d08b091fd9a06568d34c4bb5d04bdd53",
    original97_program:"26a3eeb5a7023959dede252cb0c1f63bcc50aaa4",original97_driver:"3cb15369a790ac5f391b7131b2cd06489de61ec3"
  };
  const cache={schema:"p196-depth6-compatible-physical-cache-v1",audit:provenance.cache_audit,
    source_results:[],record_count:0,records:[],
    qualification:"Empty within the explicitly audited prior dataset boundary. No five-cell, raw-only local80, ancestry, feasibility, or history record is promoted."};
  const input={schema:"p196-remaining7-depth6-phase53-through73-input-v1",source_phase:53,terminal_phase:73,
    predecessor_roots,roots,context_table,left_rows:oldInput.left_rows,
    limits:{wall_ms:45000,max_nodes:30000,max_bit_obligations:60000,max_physical_records:60000,
      max_group_witnesses:133,max_context_witnesses:1368,max_output_bytes:134217728,max_prior_records:0},
    provenance,qualification:{
      entry:"Exactly seven immutable five-prefixes, each extended by all19 sixth coefficients in source6 order.",
      parent_contexts:"All72 predecessor97 root/parent incidences are copied under each of19 sixth coefficients, yielding1368 unique new incidence IDs. source_binding is the complete unchanged predecessor context.",
      predecessor_paths:"No original97 terminal69 witness path or inlet is selected or imposed.",
      history:"At53 original z/u use this six-cell source and its own depth6 inlet; preserve to55/56, apply history56 before cropping, forget at57.",
      cache:"No compatible complete physical record was found in the audited datasets; cache is explicitly empty.",
      status:"SOURCE_ONLY_NOT_INVOKED",native:"NOT_INVOKED"}};
  return {input,cache,comparison:{schema:"p196-remaining7-depth6-input-projection-v1",checks,
    counts:{checks:checks.length,failed:0,predecessor_roots:7,predecessor_incidences:72,
      roots:133,linked_parent_incidences:1368,compatible_cache_records:0},
    operations:{literal_projection:1,physical_predicate:0,guard:0,query:0,native:0}}};
}
