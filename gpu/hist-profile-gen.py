"""Add counters to a build copy; never edit the Git vendor source."""
from pathlib import Path
s = Path('fuzz/vendor/xhistogram.c').read_text()
# Logical tree depth includes the tail-recursive right child.
s = s.replace('int line1, int count1, int line2, int count2)\n{\n\tstruct region lcs;',
              'int line1, int count1, int line2, int count2, int depth)\n{\n\tstruct region lcs;')
s = s.replace('redo:\n\tresult = -1;', 'redo:\n\thp_node(depth, count1, count2);\n\tresult = -1;')
s = s.replace('line2, lcs.begin2 - line2);', 'line2, lcs.begin2 - line2, depth + 1);')
s = s.replace('\t\t\tgoto redo;', '\t\t\tdepth++;\n\t\t\tgoto redo;')
s = s.replace('env->xdf2.dstart + 1, env->xdf2.dend - env->xdf2.dstart + 1);',
              'env->xdf2.dstart + 1, env->xdf2.dend - env->xdf2.dstart + 1, 0);')
s = s.replace('return r1->minimal_perfect_hash == r2->minimal_perfect_hash;',
              'hp_cmp(); return r1->minimal_perfect_hash == r2->minimal_perfect_hash;')
s = s.replace('tbl_idx = TABLE_HASH(index, 1, ptr);', 'hp_scan_a(); tbl_idx = TABLE_HASH(index, 1, ptr);')
s = s.replace('unsigned int b_next = b_ptr + 1;', 'hp_scan_b(); unsigned int b_next = b_ptr + 1;')
s = s.replace('lcs_found = find_lcs(xpp, env, &lcs, line1, count1, line2, count2);',
              'lcs_found = find_lcs(xpp, env, &lcs, line1, count1, line2, count2);\n\thp_result(lcs_found, lcs.begin1 == 0 && lcs.begin2 == 0);')
# Keep current node across the recursive left child, then set it at redo.
s = s.replace('result = fall_back_to_classic_diff', 'result = fall_back_to_classic_diff')
Path('build/histogram-profile.inc').write_text(s)
