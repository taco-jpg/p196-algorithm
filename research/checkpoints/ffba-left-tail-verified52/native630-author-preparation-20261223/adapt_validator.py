"""Adapt the prior static validator; never execute or import subject code."""
from common import *

old = text(OLD/"preparation/validate_native629.py")
mapping = {
    "accepted293_closure":"accepted294_closure",
    "Accepted prefix exactly628":"Accepted prefix exactly629",
    "Exactly293 selection":"Exactly294 selection",
    "Only accepted628 addition":"Only accepted629 addition",
    "files587 total bodies":"files589 total bodies",
    "expanded934934469":"expanded943418171",
    "disk1747790793":"disk1760810267",
    "total326059":"total311325",
    "native629":"native630",
    "Current628":"Current629","current628":"current629","core628":"core629",
    "Current627":"Current628","current627":"current628","core627":"core628",
    "copy_original628_selected293":"copy_original629_selected294",
    "copy_original627_selected292":"copy_original628_selected293",
    "original628":"original629","Original628":"Original629","ORIGINAL628":"ORIGINAL629",
    "original627":"original628","Original627":"Original628","ORIGINAL627":"ORIGINAL628",
    "copy628":"copy629","copy627":"copy628",
    "selected293":"selected294","Selected293":"Selected294","SELECTED293":"SELECTED294",
    "selected292":"selected293","Selected292":"Selected293","SELECTED292":"SELECTED293",
    "prior292":"prior293","Prior292":"Prior293","Old292":"Old293",
    "all293_and25":"all294_and24","all293":"all294",
    "Exact25":"Exact24","exact25":"exact24","Incomplete25":"Incomplete24","PASS_25":"PASS_24",
    "Fixed25/105/293":"Fixed24/103/294","targets and105":"targets and103",
    "old3-26":"old3-25","old627":"old628",
    "target_01_repair_tail_peer":"target_01_repair_cap_peer",
}
numbers = {
    628:629,627:628,293:294,292:293,586:588,587:589,25:24,26:25,105:103,107:105,
    185330882:PAIR_BYTES,181483281:185330882,745747460:TOTAL_BYTES,
    17935010808:ARTIFACT_ID,934934469:ARTIFACT_BYTES,1747790793:MINIMUM_FREE,326059:311325,
}
new = integer_map(literal_map(old,mapping),numbers)
begin = new.index("inventory=read_json(")
end = new.index("if REPAIR_PEER:",begin)
new_inventory = '''inventory=read_json(ROOT/'controls/inherited62_workflow_inventory.json')
base_observation=read_json(ROOT/'preparation/root_authority/actual_base62_workflow_inventory.json')
ck('Exact Root actual62 observation',identity(text(ROOT/'preparation/root_authority/actual_base62_workflow_inventory.json'))['sha256']=='4ee6333e4d166e22f6a3cc11824584da2c159f74779b1b1f1e7ca3a1d82ece45')
normalized=[{'path':r['path'],'git_blob':r['sha'],'bytes':r['bytes']} for r in base_observation['workflows']]
ck('Literal62 actual-base workflow entries',inventory['files']==normalized)
ck('Actual base commit/tree',base_observation['base']==AUTHORITY_COMMIT and base_observation['tree']==AUTHORITY_TREE)
old61=read_json(OLD/'controls/inherited61_workflow_inventory.json')['files']
expected={r['path']:(r['git_blob'],r['bytes']) for r in old61}
expected[CANDIDATE['workflow']['file']]=(CANDIDATE['workflow']['git_blob'],identity(text(OLD/'controls/workflow.template.yml.txt'))['bytes'])
ck('All prior61 plus actual executed629',{r['path']:(r['git_blob'],r['bytes']) for r in inventory['files']}==expected)
ck('Executed628 absent and629 present','.github/workflows/ffba-target-pairs-native628.yml' not in expected and '.github/workflows/ffba-triple-sources-native629.yml' in expected)
ck('All62 unique inherited workflow identities',inventory['count']==len(inventory['files'])==len({r['path'] for r in inventory['files']})==62)
ck('Only one new630 gives63 total',inventory['expected_total_after_one_new630_workflow']==63)
'''
new = new[:begin]+new_inventory+new[end:]
new = new.replace('p196_native628_original628_copy292','p196_native629_original628_copy293')
put("preparation/validate_native630.py",new)
put("preparation/history/previous_static_validator.py",old)
put("preparation/history/validator_adaptation.json",{
    "schema":"p196-native630-static-validator-adaptation/v1",
    "previous":identity(old),"current":identity(new),
    "source":"Exact executed629 author validator adapted for the current tuple/target/artifact counts and Root's new actual-base62 observation schema.",
    "subject_execution":False,
})
print(js({"validator":identity(new)}))
