import hashlib, json, pathlib, re

B=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-terminal-room-0002')
setup_parent=pathlib.Path('/workspace/scratch/cap-normal-sixteen-successor-future-0002')
old=(parent/'NormalSixteenTerminalRoom.lean').read_text()
old_audit=(parent/'NormalSixteenTerminalRoomAudit.lean').read_text()
setup=(setup_parent/'NormalSixteenComplementaryEntry.lean').read_text()
module='NormalSixteenNineFilter'
old_name='same_u26_nine_one_nine_has_next_room'
new_name='same_u26_nine_one_nine_nine_next_rows'
def header(s,n):
 a=s.index('theorem '+n); return s[a:s.index(':=',a)].rstrip()
def split(h):
 start=h.index('(');depth=0
 for j in range(start,len(h)):
  depth+=(h[j]=='(')-(h[j]==')')
  if h[j]==':' and depth==0:return h[:j],h[j+1:].strip()
 raise ValueError('header')
def args(h):
 b,_=split(h);i=b.index('(');o=[]
 while i<len(b):
  if b[i]!='(':i+=1;continue
  j=i+1;depth=1
  while depth:depth+=(b[j]=='(')-(b[j]==')');j+=1
  o.extend(b[i+1:j-1].split(':',1)[0].split());i=j
 return o
def declaration(s,n):
 a=s.index('private theorem '+n)
 m=re.search(r'\n(?:private theorem|theorem|def) ',s[a+1:])
 return s[a:a+1+m.start() if m else len(s)].rstrip()+'\n'
def fp(t):
 d=t.encode() if isinstance(t,str) else t
 return {'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'mode':'100644'}

prefix=old[:old.index('private theorem row_bit')].replace('import NormalSixteenEighteenFilter','import NormalSixteenTerminalRoom',1).replace('namespace P196.Research.NormalSixteenTerminalRoom','namespace P196.Research.'+module,1)
prefix+='open P196.Research.NormalSixteenTerminalRoom\n\n'
copies=[(n,declaration(setup,n)) for n in ['row_bit','row_low','row_high','row_ng','row_grow']]
prior=declaration(setup,'frame_sixteen_nine_nine_entry')
setup_body=prior.split(':= by',1)[1]
setup_body=setup_body[:setup_body.index('  exact ⟨ql31, b31, bl31, cl31⟩')]
remove_start=setup_body.index('  have b31 : B 31 =')
remove_end=setup_body.index('  have bl31 : carry B 31 =',remove_start)
removed_b31=setup_body[remove_start:remove_end]
setup_body=setup_body[:remove_start]+setup_body[remove_end:]
setup_body=setup_body.replace('  change carry B (L + 1) = 0 at hB0\n','  change carry B (L + 1) = 0 at hB0\n  change carry C (L + 1) = 0 at hC0\n  change (∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9) at hsmall\n',1)
generic_header='''theorem future_nine_excludes_bad_next
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 33 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hFrame : Frame q L 28) (h29 : q 29 = 16) (h30 : q 30 = 9) :
    q 31 ≠ 3 ∧ q 31 ≠ 8 ∧ q 31 ≠ 12 ∧ q 31 ≠ 14 ∧
      q 31 ≠ 15 ∧ q 31 ≠ 16 ∧ q 31 ≠ 17 ∧ q 31 ≠ 18'''
tail=(B/'GENERIC_TAIL.lean.txt').read_text()
def inject(i,total):
 if total==1:return 'h'
 return '(Or.inl h)' if i==0 else '(Or.inr '+inject(i-1,total-1)+')'
tail+='  exact ⟨'+',\n    '.join('fun h => impossible '+inject(i,8) for i in range(8))+'⟩\n'
generic=generic_header+' := by'+setup_body+tail
scalars=(B/'SCALARS.lean.txt').read_text()
bind,ptype=split(header(old,old_name));_,ltype=split(header(old_audit,'literal_'+old_name))
bind=bind.replace('theorem '+old_name,'theorem '+new_name,1)
row_call='NineNextRows (U 31) (T U L 31) (R U L 31) (Q U L 31)\n      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32))'
actual_header=bind+':\n    (\n    '+ptype+') ∧\n    (Q U L 30 = 9 → '+row_call+')'
source=prefix+'\n'.join(t for _,t in copies)+'\n'+scalars+'\n'+generic+'\n'+actual_header+' := by\n'+(B/'ACTUAL_BODY.lean.txt').read_text()+'\n#print axioms future_nine_excludes_bad_next\n#print axioms '+new_name+'\nend P196.Research.'+module+'\n'
frame='(q 28 = 9 ∧ carry q 28 = 0 ∧ carry q (L - 28) = 1 ∧ nextColumns q L 28 = 9 ∧ carry (nextColumns q L) 28 = 1 ∧ carry (nextColumns (nextColumns q L) (L + 1)) 28 = 0)'
literal_generic=generic_header.replace('theorem future_nine_excludes_bad_next','theorem literal_future_nine_excludes_bad_next',1).replace('Frame q L 28',frame)
row_definition=scalars[:scalars.index('private theorem')].split(':=',1)[1].strip()
substitution={'u':'U 31','t':'T U L 31','r':'R U L 31','q':'Q U L 31','a':'carry U (L - 32)','b':'carry (T U L) (L - 32)','c':'carry (R U L) (L - 32)'}
expanded=re.sub(r'\b(u|t|r|q|a|b|c)\b',lambda m:substitution[m.group(0)],row_definition)
literal_actual=bind.replace('theorem '+new_name,'theorem literal_'+new_name,1)+':\n    (\n    '+ltype+') ∧\n    (Q U L 30 = 9 → ('+expanded+'))'
audit='import '+module+'\nnamespace P196.Research.'+module+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n\n'+literal_generic+' :=\n  future_nine_excludes_bad_next '+' '.join(args(generic_header))+'\n\n#print axioms literal_future_nine_excludes_bad_next\n\n'+literal_actual+' :=\n  '+new_name+' '+' '.join(args(actual_header))+'\n\n#print axioms literal_'+new_name+'\nend P196.Research.'+module+'Audit\n'
(B/(module+'.lean')).write_text(source);(B/(module+'Audit.lean')).write_text(audit)
interfaces={n:{'header':header(source,n),'argument_names':args(header(source,n)),'literal_audit_header':header(audit,'literal_'+n)} for n in ['future_nine_excludes_bad_next',new_name]}
(B/'PUBLIC_INTERFACES.json').write_text(json.dumps(interfaces,indent=2)+'\n')
(B/'PARENT_CONCLUSION_RETENTION.json').write_text(json.dumps({'schema':1,'parent_commit':'eb6ecb914d0a520ba4acf13c4a7292944b34a1cb','parent_readback':'44dfc16934aa9b3acdc52a1a9b50abcfc9abf852','source_conclusion':ptype,'literal_conclusion':ltype,'only_added_hypotheses':[],'argument_count':51,'new_consequence':'Q30=9 excludes Q31=3,8,12,14,15,16,17,18 using SAME future rows30/31, and leaves twelve correlated next-row alternatives; whole room and parent conclusions retained.','saved_finite_discovery_reused':{'commit':'af42ad18f6317a30c7264ab3a10de00b223208e6','file':'NEW_FUTURE_PORTS.json','executions_this_task':0}},indent=2)+'\n')
(B/'EXACT_COPY_AND_SETUP_BINDINGS.json').write_text(json.dumps({'schema':1,'supplier_commit':'af42ad18f6317a30c7264ab3a10de00b223208e6','supplier_file':'NormalSixteenComplementaryEntry.lean','exact_private_copies':[{'name':n,**fp(t),'text':t} for n,t in copies],
 'adapted_private_setup':{'original_name':'frame_sixteen_nine_nine_entry','original_complete':prior,'original_pin':fp(prior),'current_prefix':setup_body,'removed_special_q31_nine_consequence':removed_b31,'changes':['Remove the q31=9 assumption and its special B31 consequence.','Reuse every other old carry-row calculation exactly.','Add actual C nongrowth and small-output context for the new rows30/31 exclusions.']},'old_finite_enumeration_runs':0},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());p=parent/'NormalSixteenTerminalRoom.olean';deps[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest();(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalSixteenTerminalRoom',module).replace("names=['same_u26_nine_one_nine_has_next_room']","names=['future_nine_excludes_bad_next','"+new_name+"']")
(B/'verify_three_stages.py').write_text(driver)
print(json.dumps({'source':fp(source),'audit':fp(audit),'public_argument_counts':{n:len(x['argument_names']) for n,x in interfaces.items()},'dependencies':len(deps),'finite_discovery_reruns':0}))
