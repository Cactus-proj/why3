#@ use int.Int
#@ use mach.asm.X86

.text

.global f

f:
#@ assume rdi   > 0
#@ assume i32_max > sum 1 (rdi + 1)
        movq    $0,   %rax
        movq    %rdi, %rcx
        jmp     .L2
.L3:
#@ invariant 0 < rdi <= rcx
#@ invariant rax      = sum (rdi + 1) (rcx + 1)
#@ invariant i32_max >= sum  rdi      (rcx + 1)
#@ invariant i32_max >= sum  1        (rcx + 1)
        addq    %rdi,     %rax
        leaq    -1(%rdi), %rdi
.L2:    testq   %rdi,     %rdi
        jg      .L3
#@ assert rdi = 0
#@ assert rax = sum 1 (rcx + 1)
        ret


