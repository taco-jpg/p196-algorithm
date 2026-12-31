"""Build the pure two-parent adapter; no old controller or proof execution."""
from pathlib import Path
import ast,hashlib,json
D=Path(__file__).resolve().parent
base=(D/'reference132.py').read_text()
anchors=json.loads((D/'anchors.json').read_text())
head='''"""Exact132 authority for6105; pure original130 plus two original acceptances."""
import hashlib,json
from pathlib import Path, PurePosixPath
from types import ModuleType
'''
head+="ANCHORS=json.loads(r'''"+json.dumps(anchors,indent=2)+"''')\n"
head+='''TARGET="P196.Direct196Overflow.BSixTenFiveFourthReturn"
PARENTS={"13011":("P196.Direct196Overflow.BThirteenZeroElevenReturn",130,2,2),
         "352":("P196.Direct196Overflow.BThreeFiveTwoFourthBound",124,1,0)}
ROOTS={tag:"input/accepted"+tag for tag in PARENTS}
ACTION_NAMES=("strict-build","official-same-object-replay","imported-axiom-audit","full-type-audit")
'''
readers=base[base.index('def normal(p):'):base.index('    authority=C["provider_authority"]')]
middle=(D/'parts/authority_body.txt').read_text()
graph=base[base.index('    nodes=set(P["providers"])'):base.index('    accepted={}')]
tail=base[base.index('    accepted={}'):base.index('    return dict(status=')]
needle='        expected=ANCHORS["parents"][tag]\n'
assert tail.count(needle)==1
tail=tail.replace(needle,needle+(D/'parts/pending_join.txt').read_text())
start=tail.index('        if tag in ("1518","1670","1616"):');end=tail.index('\n        def control_copy',start)
tail=tail[:start]+'''        require(row["original_accepted_record"]==original,"whole original accepted record changed")
        for kind in ("outcome","registry","completion"):
            require(normal(row["evidence"][kind])==normal(expected[kind]),"selected original evidence identity differs")
        summary=[{k:x[k] for k in ("name","exit_code","status","log_sha256")} for x in outcome["actions"]]
        require(row["evidence"]["original_actions"]==summary,"original four-action summary differs")
''' +tail[end:]
start=tail.index('        # Entire original tables remain frozen;');end=tail.index('        require(len(parentC["targets"])',start)
tail=tail[:start]+(D/'parts/metadata_formats.txt').read_text()+tail[end:]
tail=tail.replace('require(tag=="composer" and kind=="audit",','require(False,')
ret='''    return dict(status="EXACT132_6105_AUTHORITY_VERIFIED_READ_ONLY",providers=132,graph_nodes=133,
                literal_original130=inherited_result,additional_original_four_gate_suppliers=2,
                original_accepted_suppliers=accepted,original_pending_rows_retained=True,
                historical_three_gate_qualifications_preserved=True,
                historical_fourth_gate_imputed=False,canonical_adoption_imputed=False,
                new_native_actions=0,accepted_provider_rebuilds=0,
                accepted_provider_replays=0,provider_object_reads=0,object_decodes_or_restorations=0)
'''
body=head+readers+middle+graph+tail+ret
ast.parse(body)
(D/'provider_authority.py').write_text(body)
print(json.dumps(dict(bytes=len(body.encode()),sha256=hashlib.sha256(body.encode()).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(body.encode())).encode()+b'\0'+body.encode()).hexdigest(),native_actions=0)))
