function verifyThreeFifteenthSource(files, H) {
  const records=[];
  const add=(id,ok,detail=null)=>records.push({id,pass:!!ok,detail});
  const J=p=>JSON.parse(files[p]);
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const fp=s=>H.fingerprint(s);
  const srcName='OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt';
  const S=files[srcName], A=files['FullTypeAudit.lean.txt'];
  const T=J('PUBLIC_TYPES.json'), C=J('ENDPOINT_CONTRACT.json'), Scope=J('SOURCE_SCOPE.json');
  const old=files['prior/ThreeZeroCut.lean.txt'], oldAudit=files['prior/ThreeZeroCutAudit.lean.txt'];
  const prior=J('authority/PRIOR_SOURCE_CONTEXT_CLOSURE.json');
  const graph=J('EXACT_SOURCE_CLOSURE.json'), inputs=J('INPUT_BINDINGS.json');
  const pending=J('PENDING_DEPENDENCIES.json'), composition=J('SOURCE_COMPOSITION.json');
  const manifest=J('SOURCE_MANIFEST.json'), recipe=J('AUTHOR_DATA_INPUT_RECIPE.json');
  add('source exact bytes/hash',eq(fp(S),T.source));
  add('audit exact bytes/hash',eq(fp(A),T.audit));
  add('scope source identity',eq(fp(S),Object.fromEntries(Object.entries(Scope.source).filter(([k])=>k!=='file'))));
  add('scope audit identity',eq(fp(A),Object.fromEntries(Object.entries(Scope.audit).filter(([k])=>k!=='file'))));
  add('only current module import',S.split('\n').filter(x=>x.startsWith('import ')).join('\n')==='import '+prior.targets[1].module);
  add('literal audit imports current module',A.split('\n')[0]==='import '+T.module);
  const endpoint=T.endpoint.split('.').at(-1),oldEndpoint=prior.targets[1].endpoint.split('.').at(-1);
  const sourceType=S.slice(S.indexOf('theorem '+endpoint)+('theorem '+endpoint).length).split(' := by\n')[0];
  const auditType=A.slice(A.indexOf('example\n')+'example'.length).split(' := by\n')[0];
  const oldSourceType=old.slice(old.indexOf('theorem '+oldEndpoint)+('theorem '+oldEndpoint).length).split(' := by\n')[0];
  const oldAuditType=oldAudit.slice(oldAudit.indexOf('example\n')+'example'.length).split(' := by\n')[0];
  add('complete source type including initial LF',sourceType===T.complete_source_type&&sourceType[0]==='\n');
  add('complete literal type including initial LF',auditType===T.complete_literal_audit_type&&auditType[0]==='\n');
  add('exact prior source type',oldSourceType===T.old_complete_source_type);
  add('exact prior literal type',oldAuditType===T.old_complete_literal_audit_type);
  const boundary='columnSum d L 9 = 17 →\n';
  const oldSplit=oldSourceType.split(boundary), newSplit=sourceType.split(boundary);
  const oldAuditSplit=oldAuditType.split(boundary), newAuditSplit=auditType.split(boundary);
  add('exact five implications/source telescope',oldSplit.length===2&&newSplit.length===2&&oldSplit[0]===newSplit[0]);
  add('exact five implications/literal telescope',oldAuditSplit.length===2&&newAuditSplit.length===2&&oldAuditSplit[0]===newAuditSplit[0]);
  add('whole prior source conclusion retained',newSplit[1]==='    (\n'+oldSplit[1]+'\n    ) ∧\n'+T.new_appendix);
  add('whole prior literal conclusion retained',newAuditSplit[1]==='    (\n'+oldAuditSplit[1]+'\n    ) ∧\n'+T.new_appendix);
  const telescope=sourceType.split(' :\n    columnSum d L 4 = 9 →')[0];
  const names=[...telescope.matchAll(/\(([A-Za-z_][A-Za-z0-9_]*)\s*:/g)].map(x=>x[1]);
  const expected=['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree'];
  add('original seventeen binders',eq(names,expected),names);
  add('original fourteen premises',names.filter(x=>!['t','d','L'].includes(x)).length===14);
  add('contract source type exact',C.complete_source_type===sourceType);
  add('contract literal type exact',C.complete_literal_audit_type===auditType);
  add('contract telescope exact',C.public_telescope===telescope);
  add('no new width predecessor model premises',!C.new_width_premise&&!C.new_predecessor_premise&&!C.new_model_premise);
  add('source scope one full endpoint',eq(Scope.exact_source_scope,{new_modules:1,endpoints:1}));
  add('source only and no current review prefilled',Scope.status==='SOURCE_ONLY_UNCOMPILED'&&Scope.current_independent_source_review===null);
  for(const token of ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 1024','set_option maxHeartbeats 8000000'])add('option '+token,S.includes(token)&&A.includes(token));
  add('no proof holes or nonkernel decision command',!/(?:\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|^axiom\s)/m.test(S+A));
  add('no broad global simplification added',!S.includes('simp_all'));
  add('full literal audit exact application',A.includes('  exact '+T.endpoint+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree'));
  add('all public endpoints audited',S.includes('#print axioms '+endpoint)&&A.includes('#print axioms '+T.endpoint));
  const bytes=s=>H.utf8(s);
  const slice=(s,a,b)=>{
    let byte=0,unit=0,start=null,end=null;
    if(a===0)start=0;
    for(const ch of s){
      byte+=bytes(ch).length;unit+=ch.length;
      if(byte===a)start=unit;
      if(byte===b){end=unit;break;}
    }
    if(start===null||end===null)throw Error('UTF8 boundary mismatch');
    return s.slice(start,end);
  };
  add('nineteen exact private copies',composition.copied_count===19&&composition.copied_declarations.length===19);
  for(const row of composition.copied_declarations){
    const from=slice(files[row.provider_file],row.provider_utf8_start,row.provider_utf8_end);
    const to=slice(S,row.target_utf8_start,row.target_utf8_end);
    add('copy bytes '+row.name,from===to);
    add('copy identity '+row.name,eq(fp(from),row.identity));
    add('copy exact name '+row.name,from.startsWith('private theorem '+row.name));
    if(row.also_exact_accepted_fifth_declaration)add('accepted Fifth exact copy '+row.name,files['reference/Fifth.lean.txt'].includes(from));
  }
  add('seventeen accepted Fifth private copies',composition.accepted_fifth_exact_copies===17);
  add('four new private lemmas',composition.new_private_count===4&&composition.new_private_declarations.length===4);
  for(const row of composition.new_private_declarations){
    const body=slice(S,row.utf8_start,row.utf8_end);
    add('new lemma exact identity '+row.name,eq(fp(body),row.identity));
    add('new lemma exact header '+row.name,body.split(' := by\n')[0]===row.header);
  }
  add('twenty four theorem declarations',(S.match(/^(?:private )?theorem /gm)||[]).length===24);
  add('no generic induction recopied',composition.generic_induction_copied_or_reproved===false&&!S.includes('growing_nine_mirror_boundary_forces_high_output_cut'));
  const api=J('API_BINDINGS.json');
  add('thirteen full API headers',api.count===13&&api.headers.length===13);
  for(const row of api.headers){
    const body=files[row.file];
    add('API full provider '+row.name,eq(fp(body),row.provider));
    add('API full header '+row.name,slice(body,row.utf8_start,row.utf8_start+fp(row.header).bytes)===row.header);
    add('API header identity '+row.name,eq(fp(row.header),row.identity));
  }
  add('official core Nat mod_le',files['reference/core/NatDivBasic.lean.txt'].includes('theorem mod_le (x y : Nat) : x % y ≤ x := by'));
  add('same source namespace',S.includes('namespace '+T.module)&&S.endsWith('end '+T.module+'\n'));
  add('actual same incoming witness single extraction',S.includes('actual_incoming_three_seed\n      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree'));
  add('width transported from the same W',S.includes('_ ≤ W + 1 := Nat.add_le_add_right hW17 1\n      _ = L := hLW.symm'));
  add('same predecessor passed to next-column lemma',S.includes('incoming_sixteenth_bounds (columnSum p W) (columnSum d L) W\n      hPad hW16 hGrowP hPU hP0 hP14 hPLow15 hPHigh15'));
  add('actual old conclusion supplied before appendix',S.includes('refine ⟨hOld, ?_⟩'));
  add('actual low U fifteen zero',S.includes('have hULow15 : carry U 15 = 0 := by'));
  add('actual low T fifteen zero',S.includes('have hTLow15 : carry (T U L) 15 = 0 := by'));
  add('actual low R fifteen one',S.includes('have hRLow15 : carry (R U L) 15 = 1 := by'));
  for(const token of ['columnSum d L 15 ≠ 15','columnSum d L 15 ≠ 16','(10 ≤ columnSum d L 15 → columnSum d L 16 ≤ columnSum d L 15)','(columnSum d L 15 = 9 → 9 ≤ columnSum d L 16)'])add('new literal conclusion '+token,T.new_appendix.includes(token)&&auditType.includes(token));
  add('accepted inputs exact fifty four',inputs.accepted_count===54&&inputs.accepted_records.length===54&&eq(inputs.accepted_records,prior.accepted_records));
  add('closure accepted records exact',eq(graph.accepted_records,prior.accepted_records));
  for(let i=0;i<54;i++)add('accepted record '+i,eq(inputs.accepted_records[i],prior.accepted_records[i]));
  const old51=J('authority/ORIGINAL_ACCEPTED51_MANIFEST.json');
  add('whole original fifty one imports',old51.imports.length===51);
  const receipt=J('authority/ACCEPTED_THREE_ORIGINAL_RECEIPT.json');
  add('genuine accepted three integer counts',receipt.status==='GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION'&&receipt.accepted_modules===3&&receipt.accepted_endpoints===3&&receipt.targets.length===3);
  add('exact inherited graph plus single new edge',eq(graph.graph,[...prior.graph,[T.module,[prior.targets[1].module]]]));
  const nodes=new Set(graph.graph.map(x=>x[0]));
  add('fifty seven distinct nodes',nodes.size===57&&graph.graph.length===57);
  let project=0,standard=0;
  const order=new Map(graph.topological_order.map((m,i)=>[m,i]));
  for(const [m,ds] of graph.graph){
    add('topological node '+m,order.has(m));
    for(const d of ds){
      if(nodes.has(d)){project++;add('topological edge '+m+' <- '+d,order.get(d)<order.get(m));}
      else{standard++;add('only Std external edge '+m,d==='Std');}
    }
  }
  add('exact ninety four project edges',project===94&&graph.project_edges===94);
  add('exact five standard edges',standard===5&&graph.standard_edges===5);
  add('two pending dependencies separate',pending.count===2&&pending.pending.length===2&&graph.pending_dependencies===2);
  for(let i=0;i<2;i++){
    const row=pending.pending[i];
    add('pending source exact '+row.label,eq(fp(files[row.source_file]),row.source));
    add('pending audit exact '+row.label,eq(fp(files[row.audit_file]),row.audit));
    add('pending original public type '+row.label,row.complete_source_type===prior.targets[i].complete_source_type);
    add('pending original literal type '+row.label,row.complete_literal_audit_type===prior.targets[i].complete_literal_audit_type);
    add('pending not promoted '+row.label,row.current_status==='SOURCE_ONLY_UNCOMPILED');
  }
  const selected=[['reference/Foundation.lean.txt','P196.Foundations.LychrelDigitSums'],['reference/EightContinuation.lean.txt','P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'],['reference/OuterElevenSupport.lean.txt','P196.Actual196NongrowthAdjacency.OuterElevenSupport'],['reference/Fifth.lean.txt','P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport']];
  for(const [file,module] of selected){const row=prior.accepted_records.find(r=>r.module===module);const actual=fp(files[file]);add('selected accepted source '+module,!!row&&actual.bytes===row.source.bytes&&actual.sha256===row.source.sha256);}
  const early=J('EARLY_SOURCE_READBACK.json');
  for(const row of early.files)add('unchanged early body '+row.path,eq(fp(files[row.path]),Object.fromEntries(Object.entries(row).filter(([k])=>k!=='path'))));
  add('exact early native-free root',early.commit==='a9976829c2617aa925d106ef06ad7c8ec9961c90'&&early.parent==='71e55aad60f3b8c26dd03ad7d1184a0469f1d754');
  for(const row of manifest.rows){
    const body=files[row.path];
    add('complete manifest body '+row.path,typeof body==='string');
    if(typeof body==='string')add('full manifest identity '+row.path,eq(fp(body),Object.fromEntries(Object.entries(row).filter(([k])=>k!=='path'))));
  }
  add('manifest only two self-exclusions',eq(manifest.excluded,['AUTHOR_DATA_CHECKS.json','SOURCE_MANIFEST.json']));
  add('recipe all supplied paths exact',eq(Object.keys(files).sort(),recipe.paths.slice().sort()));
  add('no native or original action reported',Scope.native_executions===0&&Scope.model_executions===0&&Scope.original_acquisitions===0&&Scope.ref_mutations===0);
  add('P196 remains undecided',Scope.P196==='UNDECIDED');
  const failed=records.filter(x=>!x.pass);
  return {schema:1,status:failed.length?'FAIL_AUTHOR_DATA_ONLY':'PASS_AUTHOR_DATA_ONLY',check_count:records.length,failed,records,qualification:'Pure textual, byte, type-preservation, API, dependency and scope checks. These checks do not execute or establish the Lean proof; mathematical validity and elaboration remain subject to independent source review and later native evidence.'};
}
