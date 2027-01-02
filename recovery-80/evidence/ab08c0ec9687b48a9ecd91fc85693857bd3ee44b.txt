"""Byte-exact operations for the bounded report-reference repair."""
from pathlib import PurePosixPath
import ast, copy, hashlib, json, stat

def need(ok, message):
    if not ok: raise ValueError(message)

def ident(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def enc(value): return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+'\n').encode()
def canonical(value): return json.dumps(value,ensure_ascii=False,sort_keys=True,separators=(',',':'),allow_nan=False).encode()

def path(root,name):
    p=PurePosixPath(name)
    need(name and not p.is_absolute() and '..' not in p.parts and str(p)==name,'Unsafe path: '+name)
    current=root
    need(root.is_dir() and not root.is_symlink(),'Invalid root')
    for part in p.parts:
        current=current/part;need(not current.is_symlink(),'Symlink: '+str(current))
    return current

def read(p):
    s=p.lstat();need(stat.S_ISREG(s.st_mode),'Nonregular file: '+str(p))
    return p.read_bytes(),'100755' if s.st_mode&stat.S_IXUSR else '100644'

def bind(root,entry):
    raw,mode=read(path(root,entry['file']))
    need(ident(raw)==entry['identity'] and mode==entry.get('mode','100644'),'Packet binding: '+entry['file'])
    return raw

def restore_function(raw):
    n=next(n for n in ast.parse(raw).body if isinstance(n,ast.FunctionDef) and n.name=='restore_edits')
    ns={};exec(compile(ast.Module(body=[n],type_ignores=[]),'actual-restore-edits','exec'),ns)
    return ns['restore_edits']

def parser_function(raw):
    nodes=[n for n in ast.parse(raw).body if isinstance(n,(ast.Import,ast.ImportFrom,ast.FunctionDef,ast.ClassDef))]
    ns={'__name__':'bounded_actual_reference_parser'}
    exec(compile(ast.Module(body=nodes,type_ignores=[]),'actual-reference-parser','exec'),ns)
    return ns['destinations']

def forward(original,hunks):
    pieces=[];cursor=0
    for h in hunks:
        a,old,new=h['offset'],h['old'].encode(),h['new'].encode()
        need(a>=cursor and original[a:a+len(old)]==old and old!=new,'Invalid exact forward hunk')
        pieces.extend((original[cursor:a],new));cursor=a+len(old)
    return b''.join(pieces+[original[cursor:]])

def compose(original,old_hunks,prior,changes,final):
    """Preserve monotone surviving original pieces; compose replacement literals."""
    need(forward(original,old_hunks)==prior,'Original/prior replay')
    pieces=[];cursor=0
    for h in old_hunks:
        a,old,new=h['offset'],h['old'].encode(),h['new'].encode()
        if cursor<a:pieces.append(('origin',cursor,a))
        if new:pieces.append(('literal',new))
        cursor=a+len(old)
    if cursor<len(original):pieces.append(('origin',cursor,len(original)))
    def section(start,end):
        result=[];position=0
        for p in pieces:
            size=p[2]-p[1] if p[0]=='origin' else len(p[1]);a=max(start,position);b=min(end,position+size)
            if a<b:
                result.append(('origin',p[1]+a-position,p[1]+b-position) if p[0]=='origin' else ('literal',p[1][a-position:b-position]))
            position+=size
        need(position==len(prior),'Origin-piece length');return result
    composed=[];cursor=0
    for h in changes:
        a,old,new=h['offset'],h['old'].encode(),h['new'].encode()
        need(a>=cursor and prior[a:a+len(old)]==old,'Prior exact span')
        composed.extend(section(cursor,a))
        if new:composed.append(('literal',new))
        cursor=a+len(old)
    composed.extend(section(cursor,len(prior)))
    need(b''.join(original[p[1]:p[2]] if p[0]=='origin' else p[1] for p in composed)==final,'Final piece replay')
    hunks=[];pending=[];cursor=0
    for p in composed:
        if p[0]=='literal':pending.append(p[1]);continue
        a,b=p[1:];need(a>=cursor,'Nonmonotone original pieces')
        old,new=original[cursor:a],b''.join(pending)
        if old!=new:hunks.append({'offset':cursor,'old':old.decode(),'new':new.decode()})
        pending=[];cursor=b
    old,new=original[cursor:],b''.join(pending)
    if old!=new:hunks.append({'offset':cursor,'old':old.decode(),'new':new.decode()})
    need(forward(original,hunks)==final,'Composed hunk replay')
    return hunks,{'method':'monotone-original-piece-composition','prior_hunks':len(old_hunks),'followup_hunks':len(changes),'composed_hunks':len(hunks),
                  'unchanged_original_bytes':sum(p[2]-p[1] for p in composed if p[0]=='origin'),
                  'whole_file_diff_or_wholesale_hash_replacement':False}

def render_row(row):return ('    '+json.dumps(row,ensure_ascii=False,indent=2).replace('\n','\n    ')).encode()


def render_compact_row(row):
    """Remove only JSON whitespace inside the unchanged streaming row envelope."""
    original = render_row(row)
    need(original.startswith(b"    {\n") and original.endswith(b"\n    }"),
         "Nonempty canonical record envelope")
    compact = bytearray()
    quoted = escaped = False
    for byte in original[6:-6]:
        if quoted:
            compact.append(byte)
            if escaped:
                escaped = False
            elif byte == 92:
                escaped = True
            elif byte == 34:
                quoted = False
        elif byte == 34:
            compact.append(byte)
            quoted = True
        elif byte not in (9, 10, 13, 32):
            compact.append(byte)
    need(not quoted and not escaped, "Complete compact record string")
    result = b"    {\n      " + bytes(compact) + b"\n    }"
    need(len(result) <= len(original), "Compact record does not grow")
    return result


def exact_row_preimage(raw, row):
    """Admit only the literal legacy rendering or its framed compact counterpart."""
    if raw.startswith(b'    {\n      "$p196_gzip_record_v1":'):
        import manifest_record_codec as E
        return E.exact_preimage(raw, row, render_row, render_compact_row)
    return raw == render_row(row) or raw == render_compact_row(row)


def render_like(before, row):
    if before.startswith(b'    {\n      "$p196_gzip_record_v1":'):
        import manifest_record_codec as E
        return E.render_like(before, row, render_row)
    return render_row(row)


def selected_row_preimage(raw_map, row):
    """Locate one exact legacy or framed-compact preimage, rejecting ambiguity."""
    if b'\n  "physical_manifest_encoding": ' in raw_map:
        import maintenance_preservation_map as B
        matches = [raw_map[e[4]:e[5]] for e in B.events(raw_map)
                   if e[0] == "row" and canonical(e[3]) == canonical(row)]
        need(len(matches) == 1 and exact_row_preimage(matches[0], row),
             "Nonunique complete encoded logical row")
        return matches[0]
    legacy = render_row(row)
    forms = [legacy]
    if legacy.startswith(b"    {\n") and legacy.endswith(b"\n    }"):
        compact = render_compact_row(row)
        if compact != legacy:
            forms.append(compact)
    counts = [(form, raw_map.count(form)) for form in forms]
    need(sum(count for _, count in counts) == 1, "Nonunique literal row")
    return next(form for form, count in counts if count == 1)


def map_update(old_map,overlay,packet):
    if b'\n  "physical_manifest_encoding": ' in old_map:
        import sys
        import maintenance_preservation_map as B
        return B.update(old_map, overlay, packet, sys.modules[__name__])
    doc=json.loads(old_map);need(doc['base_commit']==overlay['base_commit'],'Original baseline changed')
    expected=copy.deepcopy(doc);splices=[];appends=[];applied=reused=0
    for op in overlay['operations']:
        c,selector=op['collection'],op['selector']
        matches=[(i,r) for i,r in enumerate(doc[c]) if all(r.get(k)==v for k,v in selector.items())]
        after=json.loads(bind(packet,op['after']))
        if op['operation']=='append':
            need(len(matches)<=1,'Duplicate append selector')
            if matches:need(matches[0][1]==after,'Nonidentical added row');reused+=1
            else:
                need(c=='edits','Unexpected append collection');appends.append(after);expected[c].append(after);applied+=1
            continue
        need(len(matches)==1,'Nonunique selected row: '+str(selector));i,current=matches[0]
        if current==after:reused+=1;continue
        before=json.loads(bind(packet,op['before']));need(current==before,'Changed selected row: '+str(selector))
        old,new=selected_row_preimage(old_map,before),render_row(after)
        splices.append({'offset':old_map.index(old),'before':old,'after':new,'collection':c,'selector':selector})
        expected[c][i]=after;applied+=1
    if appends:
        text=old_map.decode();marker='\n  "edits": [';need(text.count(marker)==1,'Edits array format')
        start=text.index(marker)+len(marker)-1;parsed,end=json.JSONDecoder().raw_decode(text,start)
        need(parsed==doc['edits'] and parsed,'Edits array location');cursor=end-1
        while text[cursor-1] in ' \n\r\t':cursor-=1
        need(text[cursor-1]=='}','Edit insertion preimage')
        splices.append({'offset':len(text[:cursor].encode()),'before':b'','after':b',\n'+b',\n'.join(render_row(r) for r in appends),
                        'collection':'edits','selector':{'append_paths':[r['path'] for r in appends]}})
    splices.sort(key=lambda x:x['offset']);parts=[];cursor=delta=0;inverse=[]
    for s in splices:
        a,old,new=s['offset'],s['before'],s['after'];need(a>=cursor and old_map[a:a+len(old)]==old,'Map splice overlap/preimage')
        parts.extend((old_map[cursor:a],new));cursor=a+len(old)
        inverse.append({'offset':a+delta,'before':new,'after':old});delta+=len(new)-len(old)
    new_map=b''.join(parts+[old_map[cursor:]]);need(json.loads(new_map)==expected,'Independent parsed map update')
    pieces=[];cursor=0
    for s in inverse:
        a,old,new=s['offset'],s['before'],s['after'];need(new_map[a:a+len(old)]==old,'Map inverse preimage')
        pieces.extend((new_map[cursor:a],new));cursor=a+len(old)
    need(b''.join(pieces+[new_map[cursor:]])==old_map,'Full map inverse')
    evidence={'coordinate_unit':'UTF8 bytes','map_before':ident(old_map),'map_after':ident(new_map),
              'forward':[{**s,'before':s['before'].decode(),'after':s['after'].decode()} for s in splices],
              'inverse':[{**s,'before':s['before'].decode(),'after':s['after'].decode()} for s in inverse],
              'applied_operations':applied,'already_identical_operations':reused,'all_other_map_bytes_preserved':True,
              'full_inverse_exact':True,'decoded_update_matches_independent_expected_json':True}
    return new_map,evidence
