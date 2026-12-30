from pathlib import Path
import hashlib, json

ROOT = Path('/workspace/scratch/494839441414')
OUT = Path(__file__).resolve().parent

def pin(data):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}

def save(name, value):
    data = (json.dumps(value, indent=2, ensure_ascii=False)+'\n').encode()
    (OUT/name).write_bytes(data)
    return pin(data)

paths = {
    'pure': 'runtime_pending/moving56_seventh_nine_zero_repair/source/P196/W20ScalarT240/Terminal55SevenNineAlgebra.lean',
    'actual': 'runtime_pending/moving56_seventh_nine/source/P196/W20ScalarT240/Terminal55SevenNineActual.lean',
    'parent_actual': 'runtime_pending/phase55_seven_seventh/source/P196/W20ScalarT240/Terminal55SevenSeventhActual.lean',
}
sources = {k: {'path': v, 'source': pin((ROOT/v).read_bytes())} for k,v in paths.items()}
assert sources['pure']['source']['git_blob'] == '438f3403ac20356c782b2c8cdb6ddf81cbf65189'
assert sources['actual']['source']['git_blob'] == 'c5d3947a7aacdd1a7602761e56a75c11f752eae0'
findings = [
    'The current repaired PURE438f and unchanged Actualc5d match their frozen source identities.',
    'source_nine preserves the same source55 sixth/seventh and cut7: the ninth output requires r=4/9/14 and (z+1)/10+alpha=1.',
    'zero_source isolates the zero low remainder, z=9 and alpha=0 before the source_nine cases; only r=14 survives and gives low55=1.',
    'The U=0 complement uses the same source55 state: low-dead removes beta=gamma=0 and ordinary removes beta=gamma=1.',
    'The actual low55 expression is computed from the retained seven-prefix and its actual leftLow; seed m=9/14 and y=11/13 are retained.',
    'The actual low56 expression at seventh9 is U/10 for either retained fifth3/7 and either initial low bit.',
    'All four moving endpoints use the same actual55/56/57 rows, the two actual edges, source cut7 and destination cut6, including width7.',
    'The previous reflected phase56 digit is at index6 and equals (9+beta)%10 using the same beta cut7.',
    'Ordinary and dual split on U<=9 versus U>=10; the high/low dead-end adapters retain the actual source55 low and high ports.',
    'The parent field cut55_link has type (r+alpha)/10=a; its reverse is used to replace the old actual55 cut6 in sixth56.',
    'The parent field cut57_link has type (k+gamma)/10=e; the carry theorem receives this exact equation and the same actual57 cut6.',
    'The carry equivalence retains the special U=0 complement and the boundary cases U=9 and U=18; it does not assume an independent replacement suffix.',
    'The thirteen and seventeen incoming bounds are projections of the retained IncomingBounds intersected with the exact new carry equivalence.',
    'The new ActualProfile retains the complete prior Seventh ActualProfile and every source value/cut identity; each public projection rewrites those identities.',
    'The public caller keeps only original caps/base and actual57 third5/fourth13-or17. The ninth-fiber endpoints additionally use actual56 seventh9; width is discharged internally.',
    'No compiler, numerical evaluation, accepted classifier replay, or object export was performed in this bounded review.',
]
review = {
    'schema':'P196_BOUNDED_SOURCE_CALLER_PEER_V1',
    'status':'CLOSED_NO_AMENDMENT_SOURCE_REVIEW_ONLY',
    'reviewer':'semantic_review', 'sources':sources,
    'checks':[{'name':f'check_{i+1}', 'outcome':'PASS', 'finding':v} for i,v in enumerate(findings)],
    'counts':{'bounded_checks':len(findings),'concrete_defects':0,'author_native_invocations':0,'numerical_evaluations':0,'accepted_replays':0},
    'native_qualification':'Root/Runtime report repaired438f and unchangedc5d accepted. The original4fb zero_source failure remains retained. This source peer does not replace the original native receipts or claim an independent native acceptance.',
    'conclusion':'No concrete SAME-row/carry or public-caller defect found; no source amendment requested.',
}
review_pin = save('REVIEW.json',review)
handoff = {'schema':'P196_BOUNDED_PEER_HANDOFF_V1','review':review_pin,
           'sources':sources,'status':review['status'],'scope':'Runtime moving56 seventh-nine incoming profile',
           'no_added_native_gate':True,'local_directory':str(OUT)}
handoff_pin=save('HANDOFF.json',handoff)
index=save('INDEX.json',{'schema':'P196_FILE_INDEX_V1','files':[
    {'path':'REVIEW.json',**review_pin},{'path':'HANDOFF.json',**handoff_pin}],
    'native_invocations':0,'numerical_evaluations':0})
print(json.dumps({'review':review_pin,'handoff':handoff_pin,'index':index,'checks':len(findings)}))
