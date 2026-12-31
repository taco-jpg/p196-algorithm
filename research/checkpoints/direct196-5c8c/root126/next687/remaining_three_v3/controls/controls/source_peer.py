"""Literal prior whole-source peer authority plus the exact three alpha deltas."""
from provider_authority import original_context,load
from source_alpha import verify_alpha_peers

def verify_source_peers(C,W,exact,need):
 O,oldC,oldP,M=original_context(C,W,exact,need)
 load(O/'controls/source_peer.py','original_v2_source_peer_authority').verify_source_peers(oldC,O,exact,need)
 need(C['source_peers']==oldC['source_peers'][1:],'three unchanged original whole-source peer descriptors')
 verify_alpha_peers(C,W,exact,need)
