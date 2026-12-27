from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent.parent
SHORT = 'OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport'
MODULE = 'P196.Actual196NongrowthAdjacency.' + SHORT
ENDPOINT = 'actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support'
PRIOR = 'OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport'
prior_source = (ROOT / 'reference' / ('Prior_' + PRIOR + '.lean.txt')).read_text()
prior_audit = (ROOT / 'reference' / 'Prior_FullTypeAudit.lean.txt').read_text()
types = json.loads((ROOT / 'reference' / 'Prior_PUBLIC_TYPES.json').read_text())
arrow = 'columnSum d L 9 = 17 →\n'
new_appendix = (ROOT / 'author_build' / 'NewAppendix.lean.part').read_text().rstrip()

def extend_type(s):
    assert s.count(arrow) == 1
    prefix, conclusion = s.split(arrow)
    return prefix + arrow + '    (\n' + conclusion + '\n    ) ∧\n' + new_appendix

source_type = extend_type(types['complete_source_type'])
audit_type = extend_type(types['complete_literal_audit_type'])
opens = prior_source[prior_source.index('open DecimalDigits'):prior_source.index('private theorem first_eight_coordinates')]
header = 'import P196.Actual196NongrowthAdjacency.' + PRIOR + '\n\n/-!\nSOURCE_ONLY_UNCOMPILED. The original complete telescope and prior conclusion are retained.\nThe U14 = 3, U15 = 9 branch forces Q14 = 18 and exact later SAME-history states.\nThe growing predecessor is one continuation witness; its P1 identity derives the needed width.\nNo finite-model evaluation, compiler, replay, provider acquisition or native admission is claimed.\n-/\nnamespace ' + MODULE + '\n\n' + opens
parts = ['IncomingPrefix.lean.part', 'ActualFuture.lean.part', 'RowAndScalar.lean.part', 'FutureLemmas.lean.part', 'IncomingContinuation.lean.part']
body = '\n'.join((ROOT / 'author_build' / n).read_text() for n in parts)
source = header + body + '\ntheorem ' + ENDPOINT + source_type + ' := by\n' + (ROOT / 'author_build' / 'NewPublicProof.lean.part').read_text() + '\n#print axioms ' + ENDPOINT + '\n\nend ' + MODULE + '\n'
audit_header = prior_audit[:prior_audit.index('example\n')].replace('import P196.Actual196NongrowthAdjacency.' + PRIOR, 'import ' + MODULE, 1)
audit = audit_header + 'example' + audit_type + ' := by\n  exact ' + MODULE + '.' + ENDPOINT + '\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#print axioms ' + MODULE + '.' + ENDPOINT + '\n'

def fingerprint(s):
    b = s.encode()
    return {'bytes':len(b), 'sha256':hashlib.sha256(b).hexdigest(), 'git_blob_sha1':hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'mode':'100644'}

(ROOT / (SHORT + '.lean.txt')).write_text(source)
(ROOT / 'FullTypeAudit.lean.txt').write_text(audit)
(ROOT / 'PUBLIC_TYPES.json').write_text(json.dumps({'schema':1,'module':MODULE,'endpoint':MODULE + '.' + ENDPOINT,'original_binders':17,'original_premises':14,'conclusion_implications':5,'complete_source_type':source_type,'complete_literal_audit_type':audit_type,'prior_complete_source_type':types['complete_source_type'],'prior_complete_literal_audit_type':types['complete_literal_audit_type'],'new_appendix':new_appendix,'source':dict(file=SHORT+'.lean.txt',**fingerprint(source)),'audit':dict(file='FullTypeAudit.lean.txt',**fingerprint(audit))},indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'source':fingerprint(source),'audit':fingerprint(audit),'status':'SOURCE_ONLY_UNCOMPILED'},indent=2))
