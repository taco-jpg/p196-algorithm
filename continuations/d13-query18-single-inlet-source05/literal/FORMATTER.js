function formatSavedQuery18Literal(rawResult, rawBase159, rawQuery11, rawSavedFive, template, sha256, rawBinding, rawAcceptance) {
  "use strict";
  const need=(ok,message)=>{if(!ok)throw new Error(message);};
  const nat=x=>Number.isSafeInteger(x)&&x>=0;
  const bytes=s=>unescape(encodeURIComponent(s)).length;
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
  const hex64=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
  const exactPin=x=>x&&hex40(x.blob)&&hex64(x.sha256)&&nat(x.bytes)&&x.bytes>0;
  const programPin={"blob":"3d9ceaaffdab5b6d9244eb692141cd7177c76d52","sha256":"60b45352eb7d08e2806ad53b4c2fd047877df17b8dfc941721022e56a23bb8cd","bytes":68832};
  need(typeof rawBinding==="string"&&bytes(rawBinding)<=32768,"bounded explicit future binding");
  const binding=JSON.parse(rawBinding);
  need(binding.schema==="p196-query18-literal-bound-input-v1"&&binding.status==="BOUND_ORIGINAL_RETURNED_QUERY18_AND_ACTUAL_PREREQUISITES","future input is not yet bound");
  need(same(binding.query_program,programPin),"exact reviewed Query18 program");
  need(exactPin(binding.result)&&binding.result.bytes<=16777216,"bounded original result pin");
  need(exactPin(binding.actual_acceptance)&&binding.actual_acceptance.bytes<=1048576,"bounded actual acceptance pin");
  need(binding.original_query_guard&&binding.original_query_guard.status==="RETURNED"&&binding.original_query_guard.consumed===true&&binding.original_query_guard.invocations===1&&exactPin(binding.original_query_guard.identity),"one original returned query guard");
  const SOURCES=[{"module":"P196.UniformSixRelaxationProbe.EvenFourSixEighteenRules","source_blob":"5ed8f7dc2d499e4abb5a1820c034a2f21c4cd7f8","source_sha256":"6806c22172281c9aaeef529e679ee937650594d8434f79c1e30aa4869c2a9708","source_bytes":3085,"endpoints":["UniformSixRelaxationProbe.EvenFourSixEighteenTurn.highs_forced"]},{"module":"P196.UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets","source_blob":"63dfd177b8792d54ee2df804ee1d300b093dc03f","source_sha256":"2df3a046ca2e052bb6b19efe93274f963664149ad530a9f5dce98ad9fbc9f86b","source_bytes":57483,"endpoints":["UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.values_force_twelve_inlets","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.sparse_inlets_force_full","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_sparse","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.values_force_thirteen_inlets","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.four_sparse_inlets_force_full","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_four_sparse","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.low_six_forces_low_ten","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.three_sparse_inlets_force_full","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_three_sparse","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.stencil_excluded_low_six","UniformSixRelaxationProbe.EvenFourSixEighteenSparseInlets.values_force_sixth_one"]},{"module":"P196.UniformSixRelaxationProbe.EvenFourSixEighteenPhysical","source_blob":"54d4a388498f37bba6bae6fd0739d7c4528aca6c","source_sha256":"8c6b7b1dc6d1ad9f06e6eeb60d8fbbcd486c5d267ecc90cda49ef0beeaafdd46","source_bytes":4296,"endpoints":["UniformSixRelaxationProbe.EvenFourSixEighteenTurn.rules_of_twelve_windows","UniformSixRelaxationProbe.EvenFourSixEighteenTurn.fields_rules","UniformSixRelaxationProbe.EvenFourSixEighteenTurn.fields_normalized_rules"]},{"module":"P196.UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor","source_blob":"c55cc6c207fe9c2e7055fae2743e162f53f818ec","source_sha256":"bfcee0ec5d89a41933f190b59063ffda00d215200a218f721c903412c764929d","source_bytes":9481,"endpoints":["UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.decode_reset","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.decode_step","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.monitorOK_iff","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.delta_live","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.overlap_decode","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.scan_decode_active","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.digit_pack","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.pack_digit","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_reset_zero","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_decode_reset","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_decode_step","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_monitorOK_iff","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_scan_noWord_admissible","UniformSixRelaxationProbe.FiniteSparseFourSixEighteenMonitor.packed_path_excludes_word"]},{"module":"P196.UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor","source_blob":"e7a4f7f4634011c02df97ae632ebb8e914251637","source_sha256":"31cc19d75f924f3a4780b641bd435821969ae6679e10f1933834fee3a1e1c831","source_bytes":8164,"endpoints":["UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_no_normalized_eighteen_row_word","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_normalized_packed_monitorOK","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.first228_normalized_packed_monitorOK","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_no_eighteen_row_word","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.fields_packed_monitorOK","UniformSixRelaxationProbe.FinitePhysicalSparseFourSixEighteenMonitor.first228_packed_monitorOK"]},{"module":"P196.UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor","source_blob":"a2dd8ffe8cac5e43bbd48e3e45b15d5ea68fb86f","source_sha256":"91157b8d517bf74262c7fe957eccc0ec67511e5eacaa73bb425b73ef28b061dd","source_bytes":8204,"endpoints":["UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_family_predicate","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_decode_step","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_monitorOK_iff","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.code_path_excludes_word","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.fields_code_packed_monitorOK","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.first228_code_packed_monitorOK","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.fields_normalized_code_packed_monitorOK","UniformSixRelaxationProbe.FiniteEncodedSparseFourSixEighteenMonitor.first228_normalized_code_packed_monitorOK"]},{"module":"P196.UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle","source_blob":"6d63177ac57d07e9a13537538a331189586803d7","source_sha256":"8d0458c1f3a6f0a90e1d72c2a1779d208f50ca2defb4bbee2bbf23ea313396b6","source_bytes":42202,"endpoints":["UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_seventeen_sixteen_fourteen_twelve","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_seventeen_twelve_low_one","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_eight_eight_ten_row_gap","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_seventeen_ten_row_gap","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_no_ten_row_gap","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.literal_certificate","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_certificate","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_recorded_inlets","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_row_bindings","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.infinite_monitor_steps","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.cycle_periodic","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.recurrent_nonreference","UniformSixRelaxationProbe.SeventeenSixteenFourteenTwelveProductCycle.recurrent_relaxation_witness"]}];
function accept(bundle){
 need(bundle&&bundle.status==="ACTUAL_ACCEPTED_SOURCE_OBJECT_RECEIPTS_REVIEWED"&&Array.isArray(bundle.entries)&&bundle.entries.length===SOURCES.length,"actual seven-source acceptance required");
 const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x),hex64=x=>typeof x==="string"&&/^[0-9a-f]{64}$/.test(x);
 for(let i=0;i<SOURCES.length;i++){
  const a=bundle.entries[i],s=SOURCES[i];
  need(a.module===s.module&&a.source_blob===s.source_blob&&a.source_sha256===s.source_sha256&&a.source_bytes===s.source_bytes&&a.audited_endpoints===s.endpoints.length,"exact accepted source and audit count");
  need(a.status==="passed"&&a.strict_exit===0&&a.replay_exit===0&&a.audit_exit===0&&a.same_object===true,"three actual same-object stages");
  need(a.original_master_status==="passed"||a.original_master_status==="failed","original whole-master status preserved");
  need(hex64(a.object_sha256)&&nat(a.object_bytes)&&a.object_bytes>0&&hex40(a.source_commit)&&hex40(a.receipt_commit)&&nat(a.run_id)&&a.run_id>0,"actual immutable run/object binding");
  need(hex40(a.master_blob)&&hex64(a.master_sha256)&&hex40(a.target_blob)&&hex64(a.target_receipt_sha256),"actual original raw master and target identity");
  need(a.full_intake&&hex40(a.full_intake.blob)&&hex64(a.full_intake.sha256)&&nat(a.full_intake.bytes)&&a.full_intake.bytes>0,"reviewed complete raw evidence intake");
  need(a.axioms&&same(Object.keys(a.axioms).sort(),s.endpoints.slice().sort()),"exact imported endpoint names");
  for(const name of s.endpoints)need(Array.isArray(a.axioms[name])&&a.axioms[name].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"permitted actual imported axiom map");
  need(a.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&a.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9","accepted pinned runtime");
 }
 return bundle;
}
  const pins={
    result:binding.result,
    acceptance:binding.actual_acceptance,
    base159:{sha256:"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",bytes:9570},
    query11:{sha256:"74202d160fd69f70d2403a8ff406e706340ad83b4d556b55f604d4fda481a6e8",bytes:1356314},
    savedFive:{sha256:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",bytes:1412837},
    template:{sha256:"e9ea4e07b35d582ec7f2c0617ed88aa046e29bcfb02f180145264393bc2572b5",bytes:37651}
  };
  function pinned(s,k){
    need(typeof s==="string"&&bytes(s)===pins[k].bytes&&sha256(s)===pins[k].sha256,"immutable input "+k);
    return s;
  }
  const bundle=accept(JSON.parse(pinned(rawAcceptance,"acceptance")));
  need(bundle.program&&bundle.program.sha256===programPin.sha256,"actual bundle exact program binding");
  const result=JSON.parse(pinned(rawResult,"result"));
  need(same(result.accepted_prerequisites,bundle),"same original accepted prerequisites in returned result");
  const base=JSON.parse(pinned(rawBase159,"base159"));
  const cache=JSON.parse(pinned(rawQuery11,"query11"));
  const savedFive=JSON.parse(pinned(rawSavedFive,"savedFive"));
  pinned(template,"template");
  need(result.status==="COMPLETE_COMPUTATIONAL_ONLY_PENDING_LEAN","exact result status");
  need(result.schema==="p196-saved-seventeenth-sparse-four-six-eighteen-product-v1","exact result schema");
  need(result.new_predicate?.name==="SparseFourSixEighteen"&&same(result.new_predicate.fixed_lows,[{offset:6,value:0}])&&result.new_predicate.all_other_source_lows_free===true&&same(result.predicate_scope?.low_offsets,[6]),"exact single-inlet result predicate");
  need(result.parent_nodes===2981&&result.parent_arrows===4803,"exact saved Query17 parent dimensions");
  need(nat(result.product_nodes)&&result.product_nodes>0&&result.product_nodes<=23848&&nat(result.remaining_product_transitions)&&result.remaining_product_transitions<=38424,"bounded original product dimensions");
  need(result.graph&&Array.isArray(result.graph.nodes)&&result.graph.nodes.length===result.product_nodes&&Array.isArray(result.graph.adjacency)&&result.graph.adjacency.length===result.product_nodes,"saved product arrays only");
  need(same(result.graph.node_fields,["seventeenth_parent_id","four_six_eighteen_prefix_code"]),"exact saved new payload layout");
  need(result.parent_input.blob==="b13de3467e3a507a303bcdc4a4b12a9b4bc9c63f"&&result.parent_input.sha256==="08529c874ef5b529915662933026b7cfa3c3449fb3a5ffe85be42df2823f7437"&&result.parent_input.bytes===1357136,"exact original Query17 parent binding");
  need(result.analysis&&result.analysis.rank===null,"literal branch only; a rank result produces no source");
  const cyc=result.analysis.cycle;
  need(cyc&&nat(cyc.length)&&cyc.length>0&&cyc.length<=96&&cyc.length%6===0&&Array.isArray(cyc.rows)&&cyc.rows.length===cyc.length,"bounded returned cycle, positive period divisible by six");
  const expectedFields=["product_id","seventeenth_parent_id","sixteenth_parent_id","fifteenth_parent_id","fourteenth_parent_id","thirteenth_parent_id","twelfth_parent_id","eleventh_parent_id","tenth_parent_id","ninth_parent_id","dense_base_id","original_base_id","p","w","z","x","b","low_z","low_x","high_w","high_z","high_x","high_tail_prefix_code","eight_word_prefix_code","ten_row_gap_prefix_code","seventeen_ten_row_prefix_code","eight_eight_ten_row_prefix_code","seventeen_twelve_low_one_prefix_code","seventeen_sixteen_fourteen_twelve_prefix_code","four_six_eighteen_prefix_code"];
  need(JSON.stringify(cyc.row_fields)===JSON.stringify(expectedFields),"exact cycle field layout");
  need(base.original_ids.length===159&&base.rows.length===159,"saved159 dimensions");
  need(cache.linked_cases.length===1776,"original linked case count");
  need(savedFive.graph.five_row_nodes.length===2911,"original five-row label count");
  const n=cyc.length,rotation=cyc.rows.findIndex(r=>r[12]===0);
  need(rotation>=0&&rotation<n,"first original saved phase-zero row exists");
  const originalOffsets=Array.from({length:n},(_,i)=>(i+rotation)%n);
  const rows=originalOffsets.map(i=>cyc.rows[i].slice());
  rows.forEach((r,i)=>{
    need(r.length===expectedFields.length&&r.every(nat),"saved row domain");
    need(r[12]===i%6,"phase-zero rotation identity");
    need(r[10]<159&&base.original_ids[r[10]]===r[11],"original dense/base code identity");
    const b=base.rows[r[10]];
    need(b.p===r[12]&&b.w===r[13]&&b.z===r[14]&&b.x===r[15]&&b.b===r[16],"exact saved159 observed row");
  });
  const windowCases=new Map(cyc.linked_window_cases.map(r=>[r.start_offset,r.case_ids]));
  need(windowCases.size===n/2&&cyc.linked_window_cases.length===n/2,"one recorded window per even original start");
  const linkedData=[],linkedRecords=[];
  for(let i=0;i<n;i+=2){
    const originalOffset=originalOffsets[i],ids=windowCases.get(originalOffset);
    need(Array.isArray(ids)&&ids.length===3,"recorded linked window "+originalOffset);
    for(let c=0;c<3;c++){
      const caseId=ids[c];need(nat(caseId)&&caseId<1776,"saved linked case ID");
      const old=cache.linked_cases[caseId];
      need(old&&old.id===caseId&&old.supported===true&&old.witness,"saved positive linked witness");
      const parameters=[
        ...Array.from({length:6},(_,j)=>rows[(i+j)%n][13+c]),
        ...Array.from({length:5},(_,j)=>rows[(i+j)%n][16+c]),
        ...Array.from({length:5},(_,j)=>rows[(i+j)%n][19+c])
      ];
      need(JSON.stringify(parameters)===JSON.stringify(old.parameters),"same sixteen-parameter linked lookup");
      const w=old.witness;
      need(Array.isArray(w.v)&&w.v.length===6&&Array.isArray(w.k)&&w.k.length===5&&
        Array.isArray(w.n)&&w.n.length===5&&Array.isArray(w.j)&&w.j.length===5,"exact21 witness layout");
      need([...w.v,...w.n].every(x=>nat(x)&&x<=18)&&[...w.k,...w.j].every(x=>x===0||x===1),"supplied witness numeric bounds");
      const tuple=[];
      for(let j=0;j<5;j++)tuple.push(w.v[j],w.k[j]);
      tuple.push(w.v[5]);
      for(let j=0;j<5;j++)tuple.push(w.n[j],w.j[j]);
      need(tuple.length===21,"twenty-one supplied values");
      linkedData.push(tuple);
      linkedRecords.push({new_start:i,original_start_offset:originalOffset,column:c,case_id:caseId,parameters,tuple,original_record:old});
    }
  }
  // Boundary digits come only from the ORIGINAL saved159 witness table.
  const cycleRows=[],boundaryRecords=[];
  for(let i=0;i<n;i++){
    const r=rows[i],next=rows[(i+1)%n];
    const digit=next[13]-((r[13]+r[16])%10);
    need(nat(digit)&&digit<10,"saved row boundary digit");
    const key=r[16]+","+r[19],table=base.boundary_digit_witnesses[key];
    need(Array.isArray(table)&&table.length===10,"original boundary table");
    const candidates=table.filter(x=>x.d===digit);
    need(candidates.length===1,"unique recorded boundary digit");
    const witness=candidates[0];
    need(nat(witness.v)&&witness.v<=18&&(witness.inlet===0||witness.inlet===1),"boundary witness domain");
    cycleRows.push([r[13],r[14],r[15],witness.v,witness.inlet]);
    boundaryRecords.push({new_offset:i,original_offset:originalOffsets[i],product_id:r[0],dense_base_id:r[10],original_base_id:r[11],table_key:key,digit,witness});
  }
  // Follow only the bounded supplied IDs through exact saved parent pointers.
  // No graph construction, reachability, SCC, monitor transition or mask runs.
  function ancestorLookup(productId){
    let g=result.graph,id=productId;
    const chain=[],flat=[];
    for(let depth=0;depth<20;depth++){
      need(g&&Array.isArray(g.nodes)&&id<g.nodes.length,"saved parent node");
      const node=g.nodes[id];
      need(Array.isArray(node)&&node.length>0&&node.every(nat),"saved parent payload");
      chain.push({id,node:node.slice(),fields:g.node_fields.slice()});
      flat.push(id,...node);
      if(g.parent_graph){id=node[0];g=g.parent_graph;continue;}
      need(JSON.stringify(g.node_fields)===JSON.stringify(["fifth_parent_id","new_interval_prefix_code"]),"oldest embedded graph");
      const p=node[0],pn=g.parent_node_payloads[p];
      need(Array.isArray(pn)&&pn.length===2&&pn.every(nat),"fifth payload");
      const m=pn[0],mn=g.middle_node_payloads[m];
      need(Array.isArray(mn)&&mn.length===2&&mn.every(nat),"fourth payload");
      const a=mn[0],an=g.ancestor_node_payloads[a];
      need(Array.isArray(an)&&an.length===2&&an.every(nat),"third payload");
      const fiveId=an[0],five=savedFive.graph.five_row_nodes[fiveId];
      need(five&&Array.isArray(five.path)&&five.path.length===5&&five.path.every(x=>nat(x)&&x<159),"original saved five-row label");
      flat.push(p,...pn,m,...mn,a,...an,fiveId,...five.path);
      return {chain,flat,five_id:fiveId,five_record:five,embedded_parent_payloads:{fifth:{id:p,fields:g.parent_node_fields,node:pn},fourth:{id:m,fields:g.middle_node_fields,node:mn},third:{id:a,fields:g.ancestor_node_fields,node:an}}};
    }
    throw new Error("saved parent depth bound");
  }
  const ancestry=rows.map(r=>ancestorLookup(r[0]));
  let selectedSavedEdgeLookups=0;
  for(let i=0;i<n;i++){
    const current=ancestry[i],next=ancestry[(i+1)%n];
    need(current.chain.length===next.chain.length,"same ancestry depth");
    let graph=result.graph;
    for(let d=0;d<current.chain.length;d++){
      need(graph.adjacency[current.chain[d].id].includes(next.chain[d].id),"exact saved cycle edge");
      selectedSavedEdgeLookups++;
      if(graph.parent_graph)graph=graph.parent_graph;
    }
    need(savedFive.graph.adjacency[current.five_id].includes(next.five_id),"original saved five-row arrow");
    selectedSavedEdgeLookups++;
    const expected=Array.from({length:5},(_,j)=>rows[(i+n-4+j)%n][10]);
    need(JSON.stringify(current.five_record.path)===JSON.stringify(expected),"exact closing five-row label");
    need(current.chain.length>=10,"all ten explicit ancestry IDs present");
    for(let d=0;d<10;d++)need(current.chain[d].id===rows[i][d],"saved exact ancestor ID "+d);
    need(current.chain[0].node[0]===rows[i][1],"saved seventeenth parent identity");
    need(current.chain[0].node[1]===rows[i][29],"saved four-six-eighteen after-state identity");
    need(current.chain[1].node[1]===rows[i][28],"saved seventeen-sixteen-fourteen-twelve after-state identity");
    need(current.chain[2].node[1]===rows[i][27],"saved twelve-low-one after-state identity");
    need(current.chain[3].node[1]===rows[i][26],"saved eight-eight after-state identity");
    need(current.chain[4].node[1]===rows[i][25],"saved seventeen after-state identity");
    need(current.chain[5].node[1]===rows[i][24],"saved old ten after-state identity");
    need(current.chain[6].node[1]===rows[i][23],"saved eight after-state identity");
    need(current.chain[8].node[1]===rows[i][22],"saved high-tail after-state identity");
  }
  const eight=rows.map(r=>r[23]),ten=rows.map(r=>r[24]),seventeen=rows.map(r=>r[25]),eightEight=rows.map(r=>r[26]),twelve=rows.map(r=>r[27]),nextTwelve=rows.map(r=>r[28]),fourSix=rows.map(r=>r[29]);
  need([...eight,...ten,...seventeen,...eightEight,...twelve,...nextTwelve].every(x=>nat(x)&&x<2744),"six packed state ranges");
  need(fourSix.every(x=>nat(x)&&x<6859),"new radix19 packed state range");
  need(selectedSavedEdgeLookups<=n*21,"selected edge lookup budget");
  const incoming=a=>a.map((_,i)=>a[(i+n-1)%n]);
  const originalNonref=new Set(cyc.nonreference_x_positions);
  const nonref=originalOffsets.findIndex(i=>originalNonref.has(i));
  need(nonref>=0&&nonref<n,"recorded nonreference offset");
  const nums=a=>"["+a.join(",")+"]";
  const nested=a=>"["+a.map(nums).join(",\n   ")+"]";
  const rowText="["+cycleRows.map(r=>"⟨"+r.join(",")+"⟩").join(",\n   ")+"]";
  const packed=a=>"["+a.map(x=>"⟨"+x+",by decide⟩").join(",")+"]";
  const replacements={
    "__RESULT_SHA256__":pins.result.sha256,
    "__PERIOD__":String(n),
    "__CYCLE_ROWS__":rowText,
    "__RECORDED_INLETS__":nums(rows.map(r=>r[16])),
    "__LINKED_WITNESSES__":nested(linkedData),
    "__ORIGINAL_OFFSETS__":nums(originalOffsets),
    "__ORIGINAL_IDS__":nums(rows.map(r=>r[11])),
    "__PRODUCT_IDS__":nums(rows.map(r=>r[0])),
    "__PARENT_IDS__":nums(rows.map(r=>r[1])),
    "__EIGHT_AFTER__":nums(eight),
    "__TEN_AFTER__":nums(ten),
    "__SEVENTEEN_AFTER__":nums(seventeen),
    "__EIGHT_EIGHT_AFTER__":nums(eightEight),
    "__TWELVE_AFTER__":nums(twelve),
    "__NEXT_TWELVE_AFTER__":nums(nextTwelve),
    "__FOUR_SIX_AFTER__":nums(fourSix),
    "__ANCESTOR_CONTEXTS__":nested(ancestry.map(r=>r.flat)),
    "__FIVE_ROW_HISTORIES__":nested(ancestry.map(r=>r.five_record.path)),
    "__EIGHT_INCOMING__":packed(incoming(eight)),
    "__TEN_INCOMING__":packed(incoming(ten)),
    "__SEVENTEEN_INCOMING__":packed(incoming(seventeen)),
    "__EIGHT_EIGHT_INCOMING__":packed(incoming(eightEight)),
    "__TWELVE_INCOMING__":packed(incoming(twelve)),
    "__NEXT_TWELVE_INCOMING__":packed(incoming(nextTwelve)),
    "__FOUR_SIX_INCOMING__":packed(incoming(fourSix)),
    "__NONREFERENCE_OFFSET__":String(nonref)
  };
  let source=template;
  for(const [key,value]of Object.entries(replacements)){
    need(source.split(key).length===2,"unique formatting slot "+key);
    source=source.replace(key,value);
  }
  need(!/__[_A-Z0-9]+__/.test(source),"no unfilled slot");
  const names=[...source.matchAll(/^#print axioms ([a-zA-Z0-9_]+)$/gm)].map(m=>m[1]);
  need(names.length===14,"exact fourteen audit endpoints");
  need(bytes(source)<=100000,"bounded generated source");
  const audit="import P196.UniformSixRelaxationProbe.FourSixEighteenProductCycle\n"+
    names.map(n=>"#print axioms UniformSixRelaxationProbe.FourSixEighteenProductCycle."+n).join("\n")+"\n";
  return {
    schema:"p196-query18-literal-formatting-result.v1",
    status:"FORMATTED_SAVED_LITERAL_ONLY_NOT_COMPILED",
    source,source_sha256:sha256(source),source_bytes:bytes(source),
    audit,audit_sha256:sha256(audit),audit_bytes:bytes(audit),
    period:n,original_start_phase:cyc.rows[0][12],phase_zero_rotation_offset:rotation,
    original_offset_mapping:originalOffsets,
    source_public_audits:names,
    lookup:{row_fields:expectedFields,original_cycle_rows:cyc.rows,rotated_cycle_rows:rows,
      boundary_records:boundaryRecords,linked_records:linkedRecords,
      ancestry_records:ancestry,eight_after:eight,ten_after:ten,seventeen_after:seventeen,eight_eight_after:eightEight,twelve_after:twelve,next_twelve_after:nextTwelve,four_six_after:fourSix,
      eight_incoming:incoming(eight),ten_incoming:incoming(ten),seventeen_incoming:incoming(seventeen),eight_eight_incoming:incoming(eightEight),twelve_incoming:incoming(twelve),next_twelve_incoming:incoming(nextTwelve),four_six_incoming:incoming(fourSix),
      nonreference_new_offset:nonref,nonreference_original_offset:originalOffsets[nonref]},
    original_input_pins:pins,future_bound_input:binding,
    operation_counts:{formatting_passes:1,supplied_rows:n,boundary_digit_lookups:n,
      cached_linked_witness_lookups:linkedRecords.length,selected_saved_edge_lookups:selectedSavedEdgeLookups,
      graph_queries:0,old_formatter_calls:0,old_mapper_calls:0,SCC_runs:0,support_searches:0,
      monitor_factory_calls:0,monitor_transition_calls:0,finite_mask_evaluations:0,Lean_calls:0},
    qualifications:{all_old_certificate_predicates_retained:true,
      seven_saved_monitor_streams:true,closing_states_not_reset:true,inherited_overlap_state10_retained:true,
      new_overlap_state18_lengths1_and12:true,new_packed_state_bound:6859,
      same_linked21tuple_per_even_window:true,full_graph_coverage_claimed:false,
      physical_realization_claimed:false,hidden_period_assumed:false,minimal_period_claimed:false,
      native_acceptance:false}
  };
}
