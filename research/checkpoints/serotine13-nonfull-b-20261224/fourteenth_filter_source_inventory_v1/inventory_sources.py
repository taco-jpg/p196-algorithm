from pathlib import Path
import json,re,hashlib,datetime
R=Path('/workspace/scratch/4b38b451f007');O=R/'p196_fourteenth_filter_inventory_v1';G=R/'nonfull_b_thirteenth_controls_hosted_v1/gate'
pinpath=G/'pins.json';pins=json.loads(pinpath.read_text())
raw=[
('p196_fourteenth_prefix_queries','BDeltaOneFourteenthProfiles','a8a084ecf4c3ee3a5737fe36504a96ccc3f078f7648af2cf869ff1571eee94d3'),
('p196_fourteenth_prefix_queries','BDeltaOneFourteenthClock','f82f920682f58655f3e43e3571ea9c8c1fb8ddca200a05840e4f071dd1f04eeb'),
('p196_fourteenth_prefix_products','BFourteenthGrowthPrefixDefs','355ee6e2a89de11052d1ced7445b23c5d992ab315bce17f8b7ae22dde56adb2a'),
('p196_fourteenth_prefix_products','BFourteenthNongrowthPrefixControl','9ef1019d603c52815e3b6c2e226a1ed04d276048a6c1c214d68837bff7861c47'),
('p196_fourteenth_growth_actual','BFourteenthGrowthPrefixActual','b93576c2efecde7de498f319981a11ef379b50a704cbcec390f811477da2a7ec'),
('p196_fourteenth_growth_actual','BDeltaOneFourteenthNongrowth','0177b8073f394e29c168b7a31594bd7ee1218cd19bd3d10bdc14bfca2ec0d7bc'),
('p196_fourteenth_zero_prefix','BFourteenthZeroPrefixDefs','d6434ebef4e43b9a6c447b79067d06f21d92c7292a2b7e0a25f8707ea8aff2af'),
('p196_fourteenth_zero_prefix','BFourteenthZeroPrefixActual','f1971a9bd2f1720321ab1276372480f5424c57f21de84e51dee47dc9748b0d92'),
('p196_fourteenth_zero_prefix','BDeltaOneFourteenthRefined','5e5b0006ce44685dc67828a212d4d82ebeb1c98a07dc701ec352fb48ebb8f7c4'),
('p196_fourteenth_growth_queries','BDeltaOneFourteenthGrowthProfiles','495d2629268b8a935bee2ebeef1b4eb7c20e65133886014fdcda32480dd6c35d'),
('p196_fourteenth_growth_queries','BDeltaOneFourteenthGrowthClock','0c9bb991717964536bcc5ce02ae6d753c709559addbf4d835bc2a7b95543a315'),
('p196_fourteenth_complementary_growth_product','BFourteenthComplementaryGrowthPrefix','4cc99404cb7452e16106188f394b2a38197bdeb8d94d232d36212c15f4a8590b'),
('p196_thirteenth_correlated_filter','BThirteenthCorrelatedHistoryFilter','6d30191f0605871c7a7a47c7b607aae61f2f3490ac9bf2c450f299192c2b7c9f'),
('p196_thirteenth_correlated_filter','BThirteenthCorrelatedHistoryFilterCert','09a420a7ea5f23393389d8b49ad71ea4c9cd768d415ab6b968bb0600318a0483'),
('p196_thirteenth_complementary_center','BThirteenthComplementaryCenterSpec','590b2673a62733d76021172b6466ad8e5ca4bf2ee583be75d7135191b663f6f6'),
('p196_thirteenth_complementary_filter','BThirteenthComplementaryHistoryFilter','191dc31d0734cb2a2d78acc3e5be3ca9dcb287ed4e3ccc1dbd5410ea2689d64c'),
('p196_thirteenth_complementary_filter','BThirteenthComplementaryHistoryFilterCert','1c68218e3b200d7e9fa44dcfaca9d0b746c7c19b17eadab66e94a5dd232caff1')]
def sha(b):return hashlib.sha256(b).hexdigest()
def imports(s):
 out=[]
 for line in re.findall(r'(?m)^import[ \t]+([^\r\n]+)',s):
  for x in line.split('--',1)[0].split():
   assert re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',x),x
   out.append(x)
 return out
cand={}
for dirname,name,expected in raw:
 path=R/dirname/(name+'.lean.txt');apath=R/dirname/(name+'.ImportedAudit.lean.txt')
 b=path.read_bytes();a=apath.read_bytes();assert sha(b)==expected,(name,sha(b),expected)
 text=b.decode();audit=a.decode();namespace=re.search(r'(?m)^namespace ([A-Za-z0-9_.]+)',text).group(1)
 names=re.findall(r'(?m)^#print axioms ([A-Za-z0-9_.]+)',text)
 names=[x if x.startswith('P196Research13.') else namespace+'.'+x for x in names]
 anames=re.findall(r'(?m)^#print axioms ([A-Za-z0-9_.]+)',audit)
 assert names==anames,(name,names,anames)
 examples=len(re.findall(r'(?m)^example\b',audit));assert examples==len(names),(name,examples,len(names))
 m='P196Research13.'+name
 cand[m]={'module':m,'namespace':namespace,'source_path':str(path),'source_sha256':sha(b),'source_bytes':len(b),'imports':imports(text),'audit_path':str(apath),'audit_sha256':sha(a),'audit_bytes':len(a),'audited_endpoints':names,'full_type_examples':examples,'status':'SOURCE_COMPLETE_NATIVE_PENDING'}
old={};graph={}
for row in pins['accepted_research_modules']:
 b=(G/row['source_file']).read_bytes();assert sha(b)==row['source_sha256'],row['module']
 old[row['module']]={**row,'imports':imports(b.decode()),'source_path_for_inventory':str(G/row['source_file'])}
for row in pins['dependencies']:old[row['module']]=row
pending={}
for row in pins['modules']:
 b=(G/row['source_file']).read_bytes();assert sha(b)==row['source_sha256'],row['module']
 assert imports(b.decode())==row['imports']
 a=(G/row['audit_file']).read_bytes();assert sha(a)==row['audit_sha256'],row['module']
 pending[row['module']]={**row,'source_path_for_inventory':str(G/row['source_file']),'audit_path_for_inventory':str(G/row['audit_file']),'status':'AWAIT_GENUINE_CURRENT_THIRTEENTH_GATE_ACCEPTANCE','object_sha256':None,'acceptance_run':None,'acceptance_receipt':None}
allrows={**old,**pending,**cand};assert len(allrows)==len(old)+len(pending)+len(cand)
vis=set();active=set();topo=[];external=set()
def visit(m):
 if m in vis:return
 if m not in allrows:
  assert not (m.startswith('P196') or m.startswith('DeltaOne')),('unresolved project import',m)
  external.add(m);return
 assert m not in active,('cycle',m)
 active.add(m)
 for x in allrows[m]['imports']:visit(x)
 active.remove(m);vis.add(m);topo.append(m)
for m in cand:visit(m)
used_pending=[pending[m] for m in topo if m in pending]
used_old_p196=[old[m] for m in topo if m.startswith('P196.')]
used_old_research=[old[m] for m in topo if m in old and not m.startswith('P196.')]
neworder=[cand[m] for m in topo if m in cand]
assert len(neworder)==17 and sum(x['full_type_examples'] for x in neworder)==37
review=R/'p196_fourteenth_growth_actual/root_actual14_structure_review.json'
reviewbytes=review.read_bytes();assert sha(reviewbytes)=='37aadc67ea227c9ca13c467e35b07dfed012cf2825a4873bc263ca7e3d54a42e'
(O/'root_actual14_structure_review.json').write_bytes(reviewbytes)
source_records={k:sha((R/k/'publication_receipt.json').read_bytes()) for k in ['p196_fourteenth_growth_checkpoint_v1','p196_fourteenth_zero_checkpoint_v1','p196_fourteenth_complementary_publication','p196_thirteenth_complementary_filter_publication']}
report={'status':'UNFROZEN_SOURCE_DEPENDENCY_INVENTORY_ONLY','created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'pins_basis_path':str(pinpath),'pins_basis_sha256':sha(pinpath.read_bytes()),'proposed_new_modules':len(neworder),'proposed_new_audited_endpoints':sum(x['full_type_examples'] for x in neworder),'new_modules_dependency_first':neworder,'awaiting_current_thirteenth_gate':used_pending,'existing_accepted_research_metadata_only':used_old_research,'existing_accepted_p196_metadata_only':used_old_p196,'counts':{'new_modules':len(neworder),'new_endpoints':sum(x['full_type_examples'] for x in neworder),'awaiting_current13_modules':len(used_pending),'old_research_imports':len(used_old_research),'old_p196_imports':len(used_old_p196)},'standard_runtime_imports':sorted(external),'required_extra_new_module':'P196Research13.BThirteenthComplementaryCenterSpec','joint_fourteenth_history_consumer':{'status':'OWNER_SOURCE_PENDING_NOT_IN_COUNT','owner':'root/nonfull_b_math','source_sha256':None,'audited_endpoints':None},'future_acceptance_requirements':['Every reused current13 object must be bound to its genuine successful compile, same-object official checker and full-type imported audit receipt; no pending object is labeled accepted here','Reuse-only helper needs a separately reviewed full-type-audit branch binding exact original audit bytes/SHA256 and exact printed targets, while retaining the legacy short-audit branch','No current13 candidate, source, audit, workflow or pin was modified','Final following-gate scope remains root-owned and unfrozen until the joint original14 consumer and actual current13 outcomes are available'],'source_publication_receipt_hashes':source_records,'root_actual14_review_sha256':sha(reviewbytes),'native_processes':0,'objects_copied':0,'new_mathematical_queries':0,'workflow_or_ref_changes':0}
(O/'source_dependency_inventory.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'path':str(O/'source_dependency_inventory.json'),'sha256':sha((O/'source_dependency_inventory.json').read_bytes()),'counts':report['counts'],'awaiting_current13':[x['module'] for x in used_pending],'new_order':[x['module'] for x in neworder],'standard_runtime_imports':sorted(external)}))
