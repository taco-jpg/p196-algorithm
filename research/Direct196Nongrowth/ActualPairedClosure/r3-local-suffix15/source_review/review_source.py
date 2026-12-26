#!/usr/bin/env python3
"""Independent exact-delta/source-contract review. Standard-library data only."""
import argparse
import hashlib
import json
import re
from pathlib import Path

PACKET = {'bytes': 812886, 'sha256': 'ee80964e9ea1c79354371e6ad1ffed3fa13c2c035dfe0da815f9f525b97c876e', 'git_blob': '56b4d9aff0a5a9f9543950fbbc8d939b0a51fa40'}
CONTROL = {'bytes': 1600721, 'sha256': '766d39cd4d84f2ce5382a2de5df3feac6caece89019c2206bcb742cec37b10aa', 'git_blob': '3bcb1b1d25e13332334c13fc5d7bd22271fb4109'}
PREFIX_REVIEW = {'bytes': 586484, 'sha256': '4cde3c3671228b7abaa43ece948046bdde3f563b3a0f365a58d856ef3a982134', 'git_blob': '88adee6fa2734d0d51063bc10dfb95d4584e69b6'}
OWNER = '03ab88a1a975dde1c055ed7f51e82d6ac28a81e0'
PREFIX = 'research/Direct196Nongrowth/ActualPairedClosure/source-repair-r3/'
SITES = {5: 3, 7: 2, 9: 9, 17: 3}
WIDTH_SITE = re.compile(r'^(?P<indent> +)have (?P<name>w[UTR]) : nextWidth (?P<row>[uTR]) L(?P<eq> *= *L) := by simp \[nextWidth,(?P<hyp>hc[UTR]|h[UTR]0)\]$', re.M)
DECL = re.compile(r'^(?P<privacy>private |protected )?(?P<kind>theorem|lemma) (?P<name>[A-Za-z0-9_\u0080-\uffff]+)\b', re.M)

def pin(value):
    b = value.encode() if isinstance(value, str) else value
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def pshape(value):
    return {k: value[k] for k in ['bytes', 'sha256', 'git_blob']}

def compact(text):
    return re.sub(r'\s+', '', text)

def declarations(text):
    matches = list(DECL.finditer(text))
    out = []
    for index, m in enumerate(matches):
        end = matches[index+1].start() if index+1 < len(matches) else len(text)
        body = text.find(':= by', m.end(), end)
        if body < 0:
            raise ValueError('Unsupported theorem-body delimiter: '+m['name'])
        out.append({'name': m['name'], 'private': bool(m['privacy']), 'start': m.start(),
                    'body': body+len(':= by'), 'end': end, 'header': text[m.start():body]})
    return out

def render_audit(m):
    return m['audit_header']+'\n'.join(m['type_examples'])+'\n'+'\n'.join('#print axioms '+e for e in m['endpoints'])+'\n'

def review(i):
    checks = []
    def check(name, condition, evidence=None):
        if not condition:
            raise ValueError('Independent source review failed: '+name)
        row = {'name': name, 'passed': True}
        if evidence is not None:
            row['evidence'] = evidence
        checks.append(row)
    def eq(name, value, expected):
        check(name, value == expected)
    eq('complete immutable current packet', pin(i['packet_raw']), PACKET)
    eq('whole reviewed R2 control', pin(i['prior_control_raw']), CONTROL)
    eq('whole independent original prefix5 review', pin(i['prefix_review_raw']), PREFIX_REVIEW)
    p = json.loads(i['packet_raw'])
    c = json.loads(i['prior_control_raw'])
    pr = json.loads(i['prefix_review_raw'])
    files = p['files']
    eq('source-only packet schema', p['schema'], 'p196-actual20-r3-width-source-repair-v1')
    eq('packet prior control binding', p['prior_control'], CONTROL)
    eq('packet records no native execution', p['native_executions'], 0)
    eq('original source-review scope uses independent prefix result', pr['proposal_scope']['modules'], 5)
    eq('original full-prefix endpoint count', pr['proposal_scope']['full_endpoints'], 5)
    eq('original failed sixth remains excluded', pr['preserved_failure']['module'], c['modules'][5]['module'])
    eq('exact twenty original source rows', set(i['original_sources']), set(c['new_order']))
    eq('exact twenty original audit rows', set(i['original_audits']), set(c['new_order']))
    eq('exact four changed module indices', [x['original_index'] for x in p['changes']], list(SITES))
    eq('exact seventeen patch spans', sum(len(x['patches']) for x in p['changes']), 17)
    eq('delta artifact equals structured changes', json.loads(files['EXACT_DELTA.json']['content']), p['changes'])
    eq('scan artifact equals complete scan', json.loads(files['SCAN.json']['content']), p['complete_source_scan'])
    for path, f in files.items():
        eq('whole packet member: '+path, pin(f['content']), pshape(f))
    eq('whole packet member count', len(files), 23)
    foundation = i['foundation_raw']
    foundation_pin = c['dependencies']['P196.Foundations.LychrelDigitSums']['source']
    eq('actual accepted Foundation source', pin(foundation), foundation_pin)
    next_width = 'def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1'
    eq('literal existing nextWidth definition count', foundation.count(next_width), 1)
    check('if_pos already present in accepted Foundation', 'rw [hout, nextWidth, if_pos hover]' in foundation)
    owner_reads = {r['path']: r for r in i['owner_readbacks']}
    eq('four whole current source-owner readbacks', len(owner_reads), 4)
    scan = p['complete_source_scan']
    eq('scan contains all twenty current original positions', len(scan), 20)
    changed = {x['original_index']: x for x in p['changes']}
    current_sources = {}
    all_full_types = []
    for index, m in enumerate(c['modules']):
        name = m['module']
        old = i['original_sources'][name]
        audit = i['original_audits'][name]
        eq('actual original source bytes '+str(index), pin(old), {'bytes': m['source_bytes'], 'sha256': m['source_sha256'], 'git_blob': m['source_git_blob']})
        eq('actual original full audit bytes '+str(index), pin(audit), {'bytes': m['audit_bytes'], 'sha256': m['audit_sha256'], 'git_blob': m['audit_git_blob']})
        eq('literal complete full audit renderer '+str(index), audit, render_audit(m))
        eq('scan exact module '+str(index), scan[index]['module'], name)
        eq('scan exact source '+str(index), scan[index]['source'], pin(old))
        eq('scan exact audit '+str(index), scan[index]['audit'], pin(audit))
        eq('scan exact endpoint count '+str(index), scan[index]['full_endpoints'], m['full_endpoint_count'])
        matches = list(WIDTH_SITE.finditer(old))
        eq('independent complete old width-site census '+str(index), len(matches), SITES.get(index, 0))
        eq('scan complete width-site vector '+str(index),
           [(r['line'],r['statement'],r['hypothesis']) for r in scan[index]['width_occurrences']],
           [(old.count('\n',0,z.start())+1,z[0],z['hyp']) for z in matches])
        if index < 5:
            eq('completed first5 explicitly unchanged '+str(index), scan[index]['scope'], 'COMPLETED_PREFIX_UNCHANGED')
            eq('completed first5 original source matches prefix review '+str(index), pin(old), pr['accepted_prefix_proposal'][index]['source'])
            eq('completed first5 original audit matches prefix review '+str(index), pin(audit), pr['accepted_prefix_proposal'][index]['audit'])
            check('completed first5 not among changed modules '+str(index), index not in changed)
        current_sources[name] = old if index not in changed else files['repaired/'+name.split('.')[-1]+'.lean.txt']['content']
        all_full_types.extend({'module': name, 'endpoint': endpoint, 'full_type_example': example,
                               'audit_pin': pin(audit), 'source_current_pin': pin(current_sources[name])}
                              for endpoint, example in zip(m['endpoints'], m['type_examples']))
    eq('all twenty-two complete intended types retained', len(all_full_types), 22)
    changes_report = []
    site_report = []
    for change in p['changes']:
        index = change['original_index']
        m = c['modules'][index]
        stem = m['module'].split('.')[-1]
        old = files['original/'+stem+'.lean.txt']['content']
        new = files['repaired/'+stem+'.lean.txt']['content']
        audit = files['audits/'+stem+'.ImportedAudit.lean.txt']['content']
        meta = files['metadata/'+stem+'.ENDPOINTS.json']['content']
        eq('exact original changed source '+stem, old, i['original_sources'][m['module']])
        eq('original source descriptor '+stem, pin(old), change['old'])
        eq('current source descriptor '+stem, pin(new), change['current'])
        eq('unchanged whole audit '+stem, audit, i['original_audits'][m['module']])
        eq('unchanged audit descriptor '+stem, pin(audit), change['audit'])
        eq('whole unchanged original endpoint metadata '+stem, pin(meta), m['metadata_pin'])
        eq('changed module full endpoint count '+stem, change['full_endpoints'], m['full_endpoint_count'])
        eq('historical source owner preserved '+stem, change['original_source_origin'], m['source_origin'])
        actual_owner = owner_reads[PREFIX+'repaired/'+stem+'.lean.txt']
        eq('actual published source owner '+stem, actual_owner['owner'], OWNER)
        eq('actual published whole source content '+stem, actual_owner['content'], new)
        eq('actual published source returned Git identity '+stem, actual_owner['git_blob'], pin(new)['git_blob'])
        eq('actual published source readback descriptor '+stem, actual_owner['pin'], pin(new))
        matches = list(WIDTH_SITE.finditer(old))
        eq('exact limited per-module patch count '+stem, len(change['patches']), SITES[index])
        decls = declarations(old)
        newdecls = declarations(new)
        eq('all public/private theorem headers byte-identical '+stem,
           [(d['name'],d['private'],d['header']) for d in newdecls],
           [(d['name'],d['private'],d['header']) for d in decls])
        rebuilt = old
        for patch in reversed(change['patches']):
            eq('exact before span '+stem+':'+str(patch['line']), old[patch['start']:patch['end']], patch['before'])
            rebuilt = rebuilt[:patch['start']]+patch['after']+rebuilt[patch['end']:]
        eq('whole current source exact forward reconstruction '+stem, rebuilt, new)
        inverse = new
        cumulative = 0
        for patch, match in zip(change['patches'], matches):
            tag = stem+':'+str(patch['line'])
            eq('exact patch start '+tag, patch['start'], match.start())
            eq('exact patch end '+tag, patch['end'], match.end())
            eq('exact original line '+tag, patch['line'], old.count('\n',0,patch['start'])+1)
            replacement = match['indent']+'have '+match['name']+' : nextWidth '+match['row']+' L'+match['eq']+' := by\n'+match['indent']+'  unfold nextWidth\n'+match['indent']+'  exact if_pos (show carry '+match['row']+' L = 0 from '+match['hyp']+')'
            eq('independently rendered typed conditional proof '+tag, patch['after'], replacement)
            eq('exact local statement untouched '+tag, patch['before'].split(' := by')[0], patch['after'].split(' := by')[0])
            eq('exact replacement growth47 bytes '+tag, len(patch['after'].encode())-len(patch['before'].encode()), 47)
            expected_class = 'OBSERVED' if index == 5 else 'PREVENTIVE'
            eq('honest observed/preventive classification '+tag, patch['classification'], expected_class)
            container = [d for d in decls if d['body'] <= patch['start'] < d['end']]
            eq('edit lies inside exactly one existing proof body '+tag, len(container), 1)
            d = container[0]
            head = compact(d['header'])
            before = compact(old[d['body']:patch['start']])
            hyp, row = match['hyp'], match['row']
            check('existing named zero-carry premise '+tag, re.search(r'\('+re.escape(hyp)+r':carry[^\n]*?=0\)', head) is not None)
            if hyp.startswith('hc'):
                check('same actual u alias '+tag, 'letu:=columnSumdL' in before)
                if row in ['T','R']:
                    check('same actual T alias '+tag, 'letT:=nextColumnsuL' in before)
                if row == 'R':
                    check('same actual R alias '+tag, 'letR:=nextColumnsTL' in before)
            elif row == 'u':
                check('same scalar U zero premise '+tag, '(hU0:carryuL=0)' in head)
            else:
                check('existing row alias normalized before local width '+tag, 'changecarry'+row+'L=0at'+hyp in before)
            current_start = patch['start']+cumulative
            eq('exact current positional replacement '+tag, new[current_start:current_start+len(patch['after'])], patch['after'])
            cumulative += len(patch['after'])-len(patch['before'])
            site_report.append({'module':m['module'],'original_line':patch['line'],'enclosing_theorem':d['name'],
                                'private_theorem':d['private'],'classification':expected_class,
                                'row':row,'premise':hyp,'before':patch['before'],'after':patch['after'],
                                'mathematics':'Unfold the existing nextWidth definition. The existing typed zero-carry proof selects the true branch by if_pos, yielding the identical equality to L.'})
        for patch in reversed(change['patches']):
            delta_before = sum(len(x['after'])-len(x['before']) for x in change['patches'] if x['start'] < patch['start'])
            position = patch['start']+delta_before
            eq('inverse replacement exact site '+stem+':'+str(patch['line']), inverse[position:position+len(patch['after'])], patch['after'])
            inverse = inverse[:position]+patch['before']+inverse[position+len(patch['after']):]
        eq('whole exact inverse restores original '+stem, inverse, old)
        eq('imports unchanged '+stem, re.findall(r'^import .+$', new,re.M), re.findall(r'^import .+$',old,re.M))
        eq('all resource/source options unchanged '+stem, re.findall(r'^set_option .+$', new,re.M), re.findall(r'^set_option .+$',old,re.M))
        eq('no residual targeted simp pattern '+stem, len(WIDTH_SITE.findall(new)), 0)
        eq('module byte growth exactly its approved sites '+stem, len(new.encode())-len(old.encode()), 47*SITES[index])
        changes_report.append({'module':m['module'],'original_index':index,'source':pin(new),'audit':pin(audit),
                               'original_source':pin(old),'source_origin':{'ref':OWNER,'path':PREFIX+'repaired/'+stem+'.lean.txt'},
                               'historical_source_origin':m['source_origin'],'endpoints':m['endpoints'],
                               'full_endpoint_count':m['full_endpoint_count'],'patch_count':len(change['patches']),
                               'unchanged_headers':[{'name':d['name'],'private':d['private'],'header':d['header']} for d in decls],
                               'metadata_pin':pin(meta),'metadata_source_authority':'Historical unchanged ENDPOINTS; current source pins are explicit in this report.'})
    eq('all seventeen actual typed replacements accounted', len(site_report), 17)
    eq('three observed fixes', sum(s['classification']=='OBSERVED' for s in site_report), 3)
    eq('fourteen preventive fixes', sum(s['classification']=='PREVENTIVE' for s in site_report), 14)
    eq('only four source bodies changed', [n for n in c['new_order'] if current_sources[n]!=i['original_sources'][n]], [x['module'] for x in p['changes']])
    failure = json.loads(files['evidence/original_result.json']['content'])
    stage = json.loads(files['evidence/original_compile.json']['content'])
    log = files['evidence/original_compile.log']['content']
    eq('same original aggregate result bytes', pin(files['evidence/original_result.json']['content']), pr['original_aggregate']['pin'])
    eq('same original failed compile record', stage, pr['preserved_failure']['record'])
    eq('same original complete failed compile log', pin(log), pr['preserved_failure']['compile_log'])
    eq('observed error positions exactly the first three repairs', re.findall(r'\.lean:(\d+):\d+: error:',log), ['317','318','319'])
    eq('failed compile names original source', stage['source_sha256'], c['modules'][5]['source_sha256'])
    eq('original aggregate stays failed', failure['status'], 'FAILED')
    eq('original total native count preserved', failure['native_processes'], 16)
    eq('original completed prefix remains five', len(failure['accepted_modules']), 5)
    eq('source packet scoped future suffix only', p['gate_scope'], {'new_modules':15,'full_endpoints':17,'new_native_stages':45,'old_modules':62,'old_native_stages':0,'closure':77})
    findings = [
        'Exactly seventeen proof spans in four suffix modules change; the independent forward and positional inverse reconstruction matches all current and original bytes.',
        'Only the three original FirstFourQCover sites at lines317-319 were observed failing. The other fourteen are preventive identical-pattern replacements in unattempted suffix modules.',
        'The accepted Foundation definition is nextWidth q L = if carry q L = 0 then L else L+1. Each new proof uses the existing zero-carry premise and if_pos to select the same L branch.',
        'The show annotation supplies the exact local carry type, so elaboration sees the same u/T/R aliases. It introduces no new hypothesis, carry choice, row or width assumption.',
        'All original public and private theorem headers are byte-identical. Every local width proposition before := by is also unchanged.',
        'All twenty-two complete audit bodies reconstruct from the already reviewed R2 control without alteration; all original ENDPOINTS files remain unchanged historical metadata.',
        'The four current source bodies were independently read in full at actual published owner03ab88a1; their complete raw Git/SHA256/size identities match the packet.',
        'The source packet predates source-owner publication and final prefix admission. Its pending labels are historical; this report binds the actual published source owner and does not itself grant admission.',
        'The original first five source/audit bodies remain byte-identical to the independently verified successful original prefix. They are not retry targets.',
        'The original aggregate FAILED result, failed compile record and entire227779-byte log are retained exactly. No later module is misrepresented as having an observed failure.',
        'Imports, helper declarations, row/carry conditions, endpoint inventories, resource options and all code outside the seventeen spans remain unchanged.',
        'The prospective suffix scope is15 modules/full17/45 stages with62 copied old modules/native0. This is a source review, not approval of a not-yet-reviewed controller.',
        'This repair is source-only. No Lean compilation, object replay, imported audit execution or performance improvement is claimed.',
        'All review execution is ordinary Python data processing. No proof binary, provider original, branch, candidate or reference action occurs.',
    ]
    return {'schema':'p196-actual20-r3-source-independent-review-v1','status':'PASS_SOURCE_API_EXACT_PROOF_DELTA_NO_NATIVE',
            'reviewer':'/root/verification_route','source_author':'/root','packet':PACKET,'prior_control':CONTROL,
            'original_prefix_independent_review':PREFIX_REVIEW,'source_owner':OWNER,'source_directory':PREFIX[:-1],
            'modules':changes_report,'all_twenty_source_inventory':{n:pin(s) for n,s in current_sources.items()},
            'complete_twenty_two_endpoint_table':all_full_types,'exact_sites':site_report,
            'site_count':17,'observed_sites':3,'preventive_sites':14,
            'accepted_foundation':foundation_pin,'literal_next_width_definition':next_width,
            'original_failure':{'aggregate':pin(files['evidence/original_result.json']['content']),'compile_record':pin(files['evidence/original_compile.json']['content']),
                                'compile_log':pin(log),'total_native_stages':16,'completed_prefix_modules':5},
            'current_scope':p['gate_scope'],'correction_required':False,
            'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,
            'execution':{'data_only_python':True,'native_processes':0,'provider_original_requests':0,'ref_actions':0,'author_program_executed':False},
            'file_inventory':{path:pin(value['content']) for path,value in files.items()}}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--input',required=True);ap.add_argument('--output',required=True);a=ap.parse_args()
    inp=Path(a.input).read_bytes();r=review(json.loads(inp));r['complete_input_pin']=pin(inp)
    out=json.dumps(r,ensure_ascii=False,indent=2)+'\n';Path(a.output).write_text(out)
    print(json.dumps({'status':r['status'],'checks':r['check_count'],'findings':r['finding_count'],'report':pin(out),'native':0}))

if __name__=='__main__':main()
