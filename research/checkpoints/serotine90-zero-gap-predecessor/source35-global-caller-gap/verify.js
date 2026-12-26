function verifySource35GlobalCaller(input) {
  const U = new Function(input.utility.source + '; return P196RawDataBytes;')();
  const checks = [];
  function ok(name, condition) { checks.push({name, pass: !!condition}); if (!condition) throw Error(name); }
  function identity(name,r){const x=U.rawIdentity(U.utf8Encode(r.content,U.LIMITS.logical_record_bytes));
    ok(name+'.Git',x.computed_git_blob===r.git_blob);ok(name+'.bytes',x.bytes===r.bytes);ok(name+'.SHA256',x.sha256===r.sha256);}
  identity('utility',{content:input.utility.source,git_blob:input.utility.git_blob,bytes:20373,sha256:U.rawIdentity(U.utf8Encode(input.utility.source,U.LIMITS.logical_record_bytes)).sha256});
  for(const [name,r] of Object.entries(input.records))identity(name,r);
  for(const c of input.issue_snapshot.selected)identity('comment.'+c.id,c);
  const source=input.records.classifier.content,audit=input.records.classifier_audit.content;
  const name='actual196_ten_four_surviving_parent_incoming_profile';
  const pos=source.indexOf('theorem '+name);
  const sh=source.slice(pos+('theorem '+name).length,source.indexOf(':=',pos)).trim();
  const ap=audit.indexOf('example ');
  const ah=audit.slice(ap+'example '.length,audit.indexOf(':=',ap)).trim();
  const review=JSON.parse(input.records.classifier_peer.content);
  const fqn='P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile.'+name;
  ok('complete source/audit statement',sh===ah);
  ok('complete retained peer type',sh===review.full_public_types[fqn]);
  ok('full15 arguments',JSON.stringify(review.argument_names[fqn])===JSON.stringify(['k','W','v','w','d','hk','hc','hW','hv','hw','hwv','h0','h1','h2','h3']));
  ok('unspecialized audit application',audit.includes(name+' k W v w d hk hc hW hv hw hwv h0 h1 h2 h3'));
  ok('source only imports Foundation',JSON.stringify(source.split('\n').filter(x=>x.startsWith('import ')))===JSON.stringify(['import P196.Foundations.LychrelDigitSums']));
  ok('positive source time',sh.includes('(hk : 0 < k)'));
  ok('minimum target width',sh.includes('(hW : 5 ≤ W)'));
  ok('same actual predecessor',sh.includes('Canonical (orbit 196 (k-1)) a L'));
  ok('full width join',sh.includes('nextWidth (columnSum a L) L = W'));
  ok('full column join',sh.includes('nextColumns (columnSum a L) L i = columnSum d W i'));
  ok('target fourth choice retained',sh.includes('(h3 : columnSum d W 3 = 9*w)'));
  ok('actual fourth coefficient correlation',sh.includes('(columnSum a L) 3 = 9 + 5*b'));
  ok('actual lower cuts',sh.includes('= [0, 0, 0, 0, b]'));
  ok('actual reflected cuts',sh.includes('= [0, 0, 0, 1, 1]'));
  ok('bit instantiated from actual carry',source.includes('Or.inr (Or.inr ⟨hv1, hw1, carry p 4,'));
  ok('no first-palindrome hypothesis in classifier type',!sh.includes('Palindrome'));
  ok('no target reflected-three hypothesis in classifier type',!sh.split(':\n    ∃')[0].includes('carry'));
  ok('five original profiles retained',review.profiles.length===5);
  ok('both target104159 branches retained',JSON.stringify(review.profiles.slice(3))===JSON.stringify([
    {target:[10,4,15,9],clock:0,p:[5,2,7,9],lo:[0,0,0,0,0],hi:[0,0,0,1,1]},
    {target:[10,4,15,9],clock:0,p:[5,2,7,14],lo:[0,0,0,0,1],hi:[0,0,0,1,1]}]));
  const follow=input.records.further_incoming.content;
  const fp=follow.indexOf('theorem actual196_five_two_seven_incoming_profile');
  const fh=follow.slice(fp,follow.indexOf(':=',fp));
  ok('R134 explicitly accepts fourth14',fh.includes('r = 10 ∨ r = 9 ∨ r = 14'));
  ok('R134 fourth14 continues to21137',fh.includes('(r = 14 ∧ z = 7 ∧ h = 0)'));
  ok('R134 fourth9 continues to21134',fh.includes('(r = 9 ∧ z = 4 ∧ h = 1)'));
  ok('R134 gives actual previous canonical row',fh.includes('Canonical (orbit 196 (k-1)) a W'));
  const early=input.records.early_donor.content;
  const ep=early.indexOf('theorem late_supplied_ten_four_four_twelve_ancestry');
  const eh=early.slice(ep,early.indexOf(':=',ep));
  ok('late donor takes explicit110 guard',eh.includes('(ht : 110≤t)'));
  ok('late donor is prefix-conditional',eh.includes('[10,4,4,12]'));
  ok('late donor stops at17',eh.includes('(t-17)')&&!eh.includes('(t-18)'));
  ok('late donor type has no palindrome assumption',!eh.includes('Palindrome'));
  const bridge=input.records.row_bridge.content;
  const dg=bridge.slice(bridge.indexOf('def DonorNongrowingRows'),bridge.indexOf('def DonorGrowingRows'));
  ok('NG donor canonical rows stop at17',JSON.stringify(Array.from(dg.matchAll(/orbit 196 \( T - (\d+) \)/g),m=>Number(m[1])))===JSON.stringify([14,15,16,17]));
  ok('NG donor retains affine ancestor',dg.includes('[ 10 , 4 + 9 * u , 6 + 9 * v , 9 * w ]'));
  ok('NG donor contains no earlier18 row',!dg.includes('T - 18'));
  const capsule=JSON.parse(input.records.original_global_caller_capsule.content);
  const open=capsule.files.find(f=>f.path==='OPEN_C3_GOAL.lean.txt');
  ok('global goal is an open definition',open.content.includes('def OriginalC3FirstHitExclusion : Prop :='));
  ok('global final canonical row',open.content.includes('Canonical (orbit 196 t) d L'));
  ok('global earlier no-palindrome premise',open.content.includes('(∀ s, s≤t → ¬ Palindrome (orbit 196 s))'));
  ok('global final-palindrome premise',open.content.includes('Palindrome (orbit 196 (t+1))'));
  ok('global zero-gap pattern',open.content.includes('wordPrefix (columnSum d L) (m+4)=ZeroGapB.target m 11'));
  ok('global final width',open.content.includes('L=2*(m+4)+3'));
  ok('global original caller keeps final overflow',open.content.includes('carry (columnSum d L) L=1'));
  ok('global source makes no closed proof claim',open.content.includes('It is not a theorem proving the proposition.'));
  const current=input.issue_snapshot.selected.find(x=>x.id===8074000909).content;
  ok('current manager records conditional18 boundary',current.includes('DOES NOT establish unconditional original13 applicability'));
  const published=input.issue_snapshot.selected.find(x=>x.id===8087043781).content;
  ok('native source acceptance is a reported existing observation',published.includes('51920114136')&&published.includes('first-edge 0bc95')&&published.includes('159 transcript checks'));
  ok('no local original or native acquisition',input.operations.lean_execution===0&&input.operations.provider_acquisition===0&&input.operations.original_log_acquisition===0);
  ok('no new proof or mutation',input.operations.new_proofs===0&&input.operations.new_lean_sources===0&&input.operations.ref_mutations===0&&input.operations.source_changes===0);
  ok('bounded search is not an absence theorem',input.bounded_searches.length===4&&input.bounded_searches.every(x=>x.results===0&&x.global_absence_claim===false));
  return {schema:'p196-source35-global-caller-boundary-checks-v1',status:'PASS_SOURCE_BOUNDARY_ONLY',passed:checks.length,failed:0,checks,
    new_mathematical_result:false,lean_execution:false,branch_selector_found:false,absence_claim:'No selector found in the inspected exact records; no repository-wide or logical absence theorem.'};
}
