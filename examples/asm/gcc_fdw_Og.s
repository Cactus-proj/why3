#@ use int.Int
#@ use mach.asm.X86

.text

.global f

f:
#@ assume to_int rdi > 0
#@ assume 0x7FFF_FFFF_FFFF_FFFF >= sum 1 (to_int rdi + 1)
        movq    $0, %rax
        mov   %rdi, %rcx
.L2:
/*@ invariant 0 < to_int rdi <= to_int rcx
           /\ to_int rax = sum (to_int rdi + 1) (to_int rcx + 1)
           /\ 0x7FFF_FFFF_FFFF_FFFF >= sum (to_int rdi) (to_int rcx + 1)
           /\ 0x7FFF_FFFF_FFFF_FFFF >= sum 1 (to_int rcx + 1)
  */
        addq    %rdi, %rax
        subq    $1, %rdi
        jne     .L2
#@ assert to_int rax = sum 1 (to_int rcx + 1)
        ret

