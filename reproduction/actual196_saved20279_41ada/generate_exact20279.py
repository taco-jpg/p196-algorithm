#!/usr/bin/env python3
"""Emit only the two application-specific Lean sources for saved action 20279.

This is literal transcription and a fixed propositional proof script. It neither
searches for a proof nor evaluates SAT/RUP or any original decimal trajectory.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
NS = 'Agent104.DFASafety.Native22Refutation'
MOD = 'P196.FoldedDFAMonitor.Native22Refutation'

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def clause(lits):
    return '[' + ', '.join(f'({abs(v)-1}, {str(v>0).lower()})' for v in lits) + ']'

def main():
    data_path = OUT / 'original_intake.json'
    raw = data_path.read_bytes()
    data = json.loads(raw)
    need(data['saved_action_id'] == 20279 and data['learned_index'] == 816, 'scope')
    originals = {}
    for name, row in data['inputs'].items():
        b = (ROOT / row['path']).read_bytes()
        need(sha(b) == row['sha256'], f'original {name} pin')
        originals[name] = b.decode('ascii')
    records = [x for x in originals['lrat'].splitlines() if x.startswith('20279 ')]
    need(records == data['records'] and len(records) == 2, 'original addition/deletion')
    need(records[1] == '20279 d 18208 0', 'separate saved deletion')
    words = list(map(int, records[0].split()))
    zero = words.index(0)
    need(words[1:zero] == [-3771, 5020], 'original learned clause')
    hints = words[zero+1:-1]
    need(hints == data['hint_ids'] and len(hints) == 185, 'all ordered original hints')
    need(len(set(hints)) == 185 and all(1 <= i <= 19462 for i in hints), 'initial hints')
    core = [x for x in originals['core'].splitlines() if x and x[0] not in 'cp']
    need(len(core) == 19462, 'original core count')
    clauses = {}
    for i in hints:
        need(core[i-1] == data['initial_clauses'][str(i)], f'initial clause {i}')
        vals = list(map(int, core[i-1].split()))
        need(vals[-1] == 0, 'clause terminator')
        clauses[i] = vals[:-1]
    need('20279,20279' in originals['projection'].splitlines(), 'existing projection row')
    formula = [clauses[i] for i in hints] + [[3771], [-5020]]
    literal = [
        'import Std.Sat.CNF', '',
        '/-! The complete original local formula for saved action20279:185 ordered',
        'initial hints followed by the two negated learned literals. The proof',
        'uses these fixed Boolean clauses directly; no SAT/RUP checker is invoked. -/',
        f'namespace {NS}.SavedRup20279Literal',
        'open Std.Sat', 'set_option autoImplicit false', 'set_option Elab.async false',
        'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
        'def literalFormula : CNF Nat :=',
        '  [' + ',\n   '.join(clause(c) for c in formula) + ']', '',
        'theorem literal_unsat : CNF.Unsat literalFormula := by',
        '  intro a', '  cases he : CNF.eval a literalFormula with',
        '  | false => rfl', '  | true =>', '    have hh := List.all_eq_true.mp he',
    ]
    used = []
    def fact(target, positive, cid, known):
        need(cid in clauses, 'fixed proof clause')
        used.append(cid)
        literal.extend([
            f'    have {"u" if positive else "n"}{target} : a {target-1} = {str(positive).lower()} := by',
            f'      have h := hh {clause(clauses[cid])} (by decide +kernel)',
            '      simpa [CNF.Clause.eval' + ''.join(', '+x for x in known) + '] using h',
        ])
    for cid, var in [(272,4894),(982,5339),(9583,5302),(9585,5917),
                     (9586,5327),(9593,5947),(10606,10234)]:
        need(clauses[cid] == [var], 'fixed unit')
        fact(var, True, cid, [])
    for var, positive in [(3771,True),(5020,False)]:
        literal.extend([
            f'    have {"u" if positive else "n"}{var} : a {var-1} = {str(positive).lower()} := by',
            f'      have h := hh {clause([var if positive else -var])} (by decide +kernel)',
            '      simpa [CNF.Clause.eval] using h',
        ])
    # The four original 22-way rows. Each alternative has the explicit saved
    # negative pair and saved transition clause; the surviving labels are fixed.
    rows = [
        (26,331,338,4894,5302,918,897),
        (19,177,186,4894,5917,2184,2163),
        (105,1894,1904,5302,5327,960,939),
        (126,2356,2373,5917,5947,2226,2205),
    ]
    row_bindings = []
    for rowid, first, survivor, source, chosen, transition_start, pair_start in rows:
        need(clauses[rowid] == list(range(first, first+22)), 'fixed positive row')
        alternatives = [v for v in range(first, first+22) if v != survivor]
        alternatives_bindings = []
        for offset, var in enumerate(alternatives):
            edgeid, pairid = transition_start+offset, pair_start+offset
            edge, pair = clauses[edgeid], clauses[pairid]
            need(edge[:2] == [-source, -var] and len(edge) == 3 and edge[2] > 0,
                 'fixed transition clause')
            output = edge[2]
            need(sorted(pair) == sorted([-output, -chosen]), 'fixed excluding pair')
            used.extend([pairid, edgeid])
            literal.extend([
                f'    have n{var} : a {var-1} = false := by',
                f'      have hn : a {output-1} = false := by',
                f'        have h := hh {clause(pair)} (by decide +kernel)',
                f'        simpa [CNF.Clause.eval, u{chosen}] using h',
                f'      have h := hh {clause(edge)} (by decide +kernel)',
                f'      simpa [CNF.Clause.eval, u{source}, hn] using h',
            ])
            alternatives_bindings.append({'variable':var,'pair_clause':pairid,
                                          'transition_clause':edgeid,'output':output})
        fact(survivor, True, rowid, ['n'+str(v) for v in alternatives])
        row_bindings.append({'positive_clause':rowid,'survivor':survivor,
                             'alternatives':alternatives_bindings})
    links = [(981,5284,[5327,5339]), (10649,10788,[10234,338]),
             (10650,10789,[10788,186]), (15815,11891,[10789,1904]),
             (15816,11165,[11891,2373])]
    for cid, target, premises in links:
        need(clauses[cid] == [-premises[0],-premises[1],target], 'fixed final link')
        fact(target, True, cid, ['u'+str(v) for v in premises])
    need(clauses[18208] == [-11165,-5284,-3771,5020], 'original closing clause')
    used.append(18208)
    literal.extend([
        f'    have hc := hh {clause(clauses[18208])} (by decide +kernel)',
        '    simp [CNF.Clause.eval, u11165, u5284, u3771, n5020] at hc', '',
        '#print axioms literal_unsat', f'end {NS}.SavedRup20279Literal', '',
    ])
    need(len(used) == 185 and set(used) == set(hints), 'every original hint retained and used')
    indices = [i-1 for i in hints]
    original = '\n'.join([
        f'import {MOD}.SavedRup20279Literal', f'import {MOD}.SavedLocalBindings', '',
        '/-! Exact binding for original saved action20279, learned index816.',
        'All185 ordered hints are original compactCore clauses. -/',
        f'namespace {NS}.SavedRup20279Original', 'open Std.Sat',
        'open RupComposition SavedTraceAccess SavedTraceAssembly',
        'set_option autoImplicit false', 'set_option Elab.async false',
        'set_option maxRecDepth 1000000', 'set_option maxHeartbeats 0', '',
        'def savedIndex : Fin 11649 := ⟨816, by decide⟩', '',
        'theorem formula_exact :',
        '    SavedLocalBindings.localFormula savedIndex =',
        '      SavedRup20279Literal.literalFormula := by',
        '  decide +kernel', '',
        'theorem local_unsat :',
        '    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) := by',
        '  rw [formula_exact]', '  exact SavedRup20279Literal.literal_unsat', '',
        'theorem hint_indices_exact :',
        '    savedHintIndices savedIndex = [' + ', '.join(map(str,indices)) + '] := by',
        '  decide +kernel', '',
        'theorem hint_indices_initial :',
        '    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by',
        '  rw [hint_indices_exact]', '  decide +kernel', '',
        'theorem compactCore_entails :',
        '    EntailsClause compactCore (learnedClause savedIndex) := by',
        '  apply entails_of_local_unsat',
        '    (hints := (savedHintIndices savedIndex).map savedClause)',
        '  · intro d hd', '    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩',
        '    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩',
        '  · exact local_unsat', '',
        '#print axioms formula_exact', '#print axioms local_unsat',
        '#print axioms hint_indices_exact', '#print axioms hint_indices_initial',
        '#print axioms compactCore_entails', f'end {NS}.SavedRup20279Original', '',
    ])
    sources = {'SavedRup20279Literal':'\n'.join(literal), 'SavedRup20279Original':original}
    target = OUT / 'lean/P196/FoldedDFAMonitor/Native22Refutation'
    target.mkdir(parents=True, exist_ok=True)
    source_rows = []
    for name, text in sources.items():
        path = target / (name+'.lean')
        need(not path.exists(), 'refuse source overwrite')
        b = text.encode('utf-8')
        path.write_bytes(b)
        source_rows.append({'module':MOD+'.'+name,'path':str(path.relative_to(OUT)),
                            'bytes':len(b),'sha256':sha(b),
                            'endpoints':[NS+'.'+name+'.'+x for x in
                               (['literal_unsat'] if name.endswith('Literal') else
                                ['formula_exact','local_unsat','hint_indices_exact',
                                 'hint_indices_initial','compactCore_entails'])]})
    manifest = {'schema':'p196-saved20279-application-specific-source-v1',
                'status':'SOURCE_ONLY_UNCOMPILED','action':20279,'learned_index':816,
                'modules':source_rows,'module_count':2,'endpoint_count':6,
                'ordered_hints':hints,'separate_deletion':records[1],
                'original_intake_sha256':sha(raw),'generator_sha256':sha(Path(__file__).read_bytes()),
                'positive_rows':row_bindings,'fixed_final_links':links,
                'all185_original_hints_used':True,'proof_executions':0,'solver_calls':0,
                'rup_checker_calls':0,'new_census':False,'accepted_proof_replays':0,
                'scope':'Only the original saved20279 local formula and compactCore consequence; full refutation remains unproved.'}
    (OUT/'source_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'status':manifest['status'],'sources':source_rows,'hints':len(hints)}))

if __name__ == '__main__':
    main()
